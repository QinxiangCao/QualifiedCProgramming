From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_delete_c_program.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_delete_c_program_spec.
Import bst_fp_delete_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_fp_lib.
Local Open Scope sac_scope.

(*----- Function replace_min -----*)

Definition replace_min_safety_wit_1 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z)  (PreH1 : (tr = (combine_tree (pt0) (tr0)))) (PreH2 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH3 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH4 : (b_v_2 <> 0)) (PreH5 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH6 : (ptr <> 0)) (PreH7 : (INT_MIN <= k)) (PreH8 : (k <= INT_MAX)) (PreH9 : (b_v <> 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v_2)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_2 fa tr0 )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition replace_min_safety_wit_2 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (INT_MIN <= b_v_key)) (PreH2 : (b_v_key <= INT_MAX)) (PreH3 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v_2 <> 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (ptr <> 0)) (PreH10 : (INT_MIN <= k)) (PreH11 : (k <= INT_MAX)) (PreH12 : (b_v <> 0)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition replace_min_safety_wit_3 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (INT_MIN <= b_v_key)) (PreH3 : (b_v_key <= INT_MAX)) (PreH4 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH5 : (tr = (combine_tree (pt0) (tr0)))) (PreH6 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH7 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH8 : (b_v_2 <> 0)) (PreH9 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH10 : (ptr <> 0)) (PreH11 : (INT_MIN <= k)) (PreH12 : (k <= INT_MAX)) (PreH13 : (b_v <> 0)),
  ((( &( "to_free" ) )) # Ptr  |-> b_v_2)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition replace_min_entail_wit_1 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v <> 0)),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v ptr tr )
|--
  EX (pt0: partial_tree)  (tr0: tree)  (b_v_2: Z) ,
  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((b) # Ptr  |-> b_v_2)
  **  (store_ptb b b ptr ptr pt0 )
  **  (store_tree b_v_2 ptr tr0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
) \/
(
forall (tr: tree) (k: Z) (ptr: Z) (b_v: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v <> 0)),
  TT && emp 
|--
  “ ((delete_min (tr)) = (combine_tree (empty_partial_tree) ((delete_min (tr))))) ”
  &&  “ (tr = (combine_tree (empty_partial_tree) (tr))) ”
  &&  emp
).

Definition replace_min_entail_wit_1_split_goal_1 :=
forall (tr: tree) (k: Z) (ptr: Z) (b_v: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v <> 0)),
  ((delete_min (tr)) = (combine_tree (empty_partial_tree) ((delete_min (tr)))))
.

Definition replace_min_entail_wit_1_split_goal_2 :=
forall (tr: tree) (k: Z) (ptr: Z) (b_v: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v <> 0)),
  (tr = (combine_tree (empty_partial_tree) (tr)))
.

Definition replace_min_entail_wit_2 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (INT_MIN <= b_v_key)) (PreH3 : (b_v_key <= INT_MAX)) (PreH4 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH5 : (tr = (combine_tree (pt0) (tr0)))) (PreH6 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH7 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH8 : (b_v_2 <> 0)) (PreH9 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH10 : (ptr <> 0)) (PreH11 : (INT_MIN <= k)) (PreH12 : (k <= INT_MAX)) (PreH13 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_3: Z) ,
  “ (tr = (combine_tree (pt0_2) (tr0_2))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0_2))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0_2))) ”
  &&  “ (b_v_3 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (tr0_2))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_3)
  **  (store_ptb &(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left") b b_v_2 ptr pt0_2 )
  **  (store_tree b_v_3 b_v_2 tr0_2 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_left <> 0)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (tr = (combine_tree (pt0) (tr0)))) (PreH9 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH10 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH11 : (b_v_2 <> 0)) (PreH12 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH13 : (ptr <> 0)) (PreH14 : (INT_MIN <= k)) (PreH15 : (k <= INT_MAX)) (PreH16 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
|--
  EX (pt0_2: partial_tree) ,
  “ (tr = (combine_tree (pt0_2) (l0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (l0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (l0))) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (l0))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  (store_ptb &(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left") b b_v_2 ptr pt0_2 )
).

Definition replace_min_return_wit_1 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right <> 0)) (PreH5 : (b_v_left = 0)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (tr = (combine_tree (pt0) (tr0)))) (PreH10 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH11 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH12 : (b_v_2 <> 0)) (PreH13 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH14 : (ptr <> 0)) (PreH15 : (INT_MIN <= k)) (PreH16 : (k <= INT_MAX)) (PreH17 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
|--
  EX (ptr_key: Z)  (ptr_value: Z)  (b_v_3: Z) ,
  “ (ptr_key = (min_key (k) (tr))) ”
  &&  “ (ptr_value = (min_value (v) (tr))) ”
  &&  “ (INT_MIN <= ptr_key) ”
  &&  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 ptr (delete_min (tr)) )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (b_v_right_value <= INT_MAX)) (PreH2 : (b_v_right_value >= INT_MIN)) (PreH3 : (b_v_right_key >= INT_MIN)) (PreH4 : (INT_MIN <= b_v_right_key)) (PreH5 : (b_v_right_key <= INT_MAX)) (PreH6 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH7 : (b_v_right <> 0)) (PreH8 : (b_v_left = 0)) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH12 : (tr = (combine_tree (pt0) (tr0)))) (PreH13 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH14 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH15 : (b_v_2 <> 0)) (PreH16 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH17 : (ptr <> 0)) (PreH18 : (INT_MIN <= k)) (PreH19 : (k <= INT_MAX)) (PreH20 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_ptb b_2 b fa ptr pt0 )
|--
  EX (b_v_3: Z) ,
  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (INT_MIN <= (min_key (k) (tr))) ”
  &&  “ ((min_key (k) (tr)) <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 ptr (delete_min (tr)) )
).

Definition replace_min_return_wit_2 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 <> 0)) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr <> 0)) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_right)
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
|--
  EX (ptr_key: Z)  (ptr_value: Z)  (b_v_3: Z) ,
  “ (ptr_key = (min_key (k) (tr))) ”
  &&  “ (ptr_value = (min_value (v) (tr))) ”
  &&  “ (INT_MIN <= ptr_key) ”
  &&  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 ptr (delete_min (tr)) )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 <> 0)) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr <> 0)) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_right)
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
|--
  EX (b_v_3: Z) ,
  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (INT_MIN <= (min_key (k) (tr))) ”
  &&  “ ((min_key (k) (tr)) <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 ptr (delete_min (tr)) )
).

Definition replace_min_partial_solve_wit_1 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z)  (PreH1 : (tr = (combine_tree (pt0) (tr0)))) (PreH2 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH3 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH4 : (b_v_2 <> 0)) (PreH5 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH6 : (ptr <> 0)) (PreH7 : (INT_MIN <= k)) (PreH8 : (k <= INT_MAX)) (PreH9 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_2)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_2 fa tr0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
|--
  “ (b_v_2 <> 0) ”
  &&  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 fa tr0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
.

Definition replace_min_partial_solve_wit_2 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 <> 0)) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr <> 0)) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
|--
  “ (b_v_right <> 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
.

Definition replace_min_partial_solve_wit_3 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right <> 0)) (PreH5 : (b_v_left = 0)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (tr = (combine_tree (pt0) (tr0)))) (PreH10 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH11 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH12 : (b_v_2 <> 0)) (PreH13 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH14 : (ptr <> 0)) (PreH15 : (INT_MIN <= k)) (PreH16 : (k <= INT_MAX)) (PreH17 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
|--
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
.

Definition replace_min_partial_solve_wit_4 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (b_v: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v_2: Z) (fa: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 <> 0)) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr <> 0)) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v <> 0)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
|--
  “ (b_v_right = 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  (store_tree b_v_left b_v_2 l0 )
  **  (store_tree b_v_right b_v_2 r0 )
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
.

Definition replace_min_which_implies_wit_1 :=
(
forall (tr: tree) (tr0: tree) (b: Z) (b_v: Z) (fa: Z)  (PreH1 : (b_v <> 0)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b_v: Z) (fa: Z)  (PreH1 : (b_v <> 0)),
  (store_tree b_v fa tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
).

Definition replace_min_which_implies_wit_2 :=
(
forall (tr: tree) (tr0: tree) (b: Z) (b_v: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b_v: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)),
  (store_tree b_v_right b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
).

(*----- Function Delete -----*)

Definition Delete_safety_wit_1 :=
forall (tr: tree) (b: Z) (x: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "fa" ) )) # Ptr  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_2 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Delete_safety_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_key >= x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (b_v <> 0)) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= x)) (PreH9 : (x <= INT_MAX)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_5 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : (INT_MIN <= b_v_key)) (PreH5 : (b_v_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH9 : (INT_MIN <= x)) (PreH10 : (x <= INT_MAX)),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_6 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : (INT_MIN <= b_v_key)) (PreH5 : (b_v_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH9 : (INT_MIN <= x)) (PreH10 : (x <= INT_MAX)),
  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_7 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right <> 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_8 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (b_v_right <> 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (b_v <> 0)) (PreH10 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH11 : (INT_MIN <= x)) (PreH12 : (x <= INT_MAX)),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ False ”
.

Definition Delete_entail_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (b_v: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )
|--
  EX (pt0: partial_tree)  (tr0: tree)  (b_v_2: Z) ,
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_ptb b b 0 0 pt0 )
  **  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 tr0 )
) \/
(
forall (tr: tree) (x: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((combine_tree (empty_partial_tree) ((tree_delete (x) (tr)))) = (tree_delete (x) (tr))) ”
  &&  emp
).

Definition Delete_entail_wit_1_split_goal_1 :=
forall (tr: tree) (x: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)),
  ((combine_tree (empty_partial_tree) ((tree_delete (x) (tr)))) = (tree_delete (x) (tr)))
.

Definition Delete_entail_wit_2_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (x < b_v_key)) (PreH2 : (INT_MIN <= b_v_key)) (PreH3 : (b_v_key <= INT_MAX)) (PreH4 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= x)) (PreH8 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left") b b_v 0 pt0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_right: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (x < b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (pt0_2: partial_tree) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (l0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left") b b_v 0 pt0_2 )
).

Definition Delete_entail_wit_2_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_key < x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (b_v <> 0)) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= x)) (PreH9 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right") b b_v 0 pt0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key < x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (b_v <> 0)) (PreH10 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH11 : (INT_MIN <= x)) (PreH12 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (pt0_2: partial_tree) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (r0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right") b b_v 0 pt0_2 )
).

Definition Delete_return_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (ptr_key: Z) (ptr_value: Z) (b_v_2: Z)  (PreH1 : (ptr_key = (min_key (b_v_key) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH2 : (ptr_value = (min_value (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH3 : (INT_MIN <= ptr_key)) (PreH4 : (ptr_key <= INT_MAX)) (PreH5 : (INT_MIN <= b_v_right_key)) (PreH6 : (b_v_right_key <= INT_MAX)) (PreH7 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH8 : (b_v_left <> 0)) (PreH9 : (b_v_right <> 0)) (PreH10 : (b_v_key >= x)) (PreH11 : (x >= b_v_key)) (PreH12 : (INT_MIN <= b_v_key)) (PreH13 : (b_v_key <= INT_MAX)) (PreH14 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH15 : (b_v <> 0)) (PreH16 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH17 : (INT_MIN <= x)) (PreH18 : (x <= INT_MAX)),
  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v (delete_min ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) )
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (ptr_key: Z) (ptr_value: Z) (b_v_2: Z)  (PreH1 : (ptr_value <= INT_MAX)) (PreH2 : (ptr_value >= INT_MIN)) (PreH3 : (ptr_key >= INT_MIN)) (PreH4 : (ptr_key = (min_key (b_v_key) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH5 : (ptr_value = (min_value (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH6 : (INT_MIN <= ptr_key)) (PreH7 : (ptr_key <= INT_MAX)) (PreH8 : (INT_MIN <= b_v_right_key)) (PreH9 : (b_v_right_key <= INT_MAX)) (PreH10 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH11 : (b_v_left <> 0)) (PreH12 : (b_v_right <> 0)) (PreH13 : (b_v_key >= x)) (PreH14 : (x >= b_v_key)) (PreH15 : (INT_MIN <= b_v_key)) (PreH16 : (b_v_key <= INT_MAX)) (PreH17 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH18 : (b_v <> 0)) (PreH19 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH20 : (INT_MIN <= x)) (PreH21 : (x <= INT_MAX)),
  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v (delete_min ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) )
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_3 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right <> 0)) (PreH5 : (b_v_left = 0)) (PreH6 : (b_v_right <> 0)) (PreH7 : (b_v_key >= x)) (PreH8 : (x >= b_v_key)) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH12 : (b_v <> 0)) (PreH13 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH14 : (INT_MIN <= x)) (PreH15 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (b_v_right_value <= INT_MAX)) (PreH2 : (b_v_right_value >= INT_MIN)) (PreH3 : (b_v_right_key >= INT_MIN)) (PreH4 : (INT_MIN <= b_v_right_key)) (PreH5 : (b_v_right_key <= INT_MAX)) (PreH6 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH7 : (b_v_right <> 0)) (PreH8 : (b_v_left = 0)) (PreH9 : (b_v_right <> 0)) (PreH10 : (b_v_key >= x)) (PreH11 : (x >= b_v_key)) (PreH12 : (INT_MIN <= b_v_key)) (PreH13 : (b_v_key <= INT_MAX)) (PreH14 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH15 : (b_v <> 0)) (PreH16 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH17 : (INT_MIN <= x)) (PreH18 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_4 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_left_key: Z) (b_v_left_value: Z) (b_v_left_left: Z) (b_v_left_right: Z)  (PreH1 : (INT_MIN <= b_v_left_key)) (PreH2 : (b_v_left_key <= INT_MAX)) (PreH3 : (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2)))) (PreH4 : (b_v_left <> 0)) (PreH5 : (b_v_right = 0)) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH11 : (b_v <> 0)) (PreH12 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH13 : (INT_MIN <= x)) (PreH14 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0_2 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0_2 )
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_left_key: Z) (b_v_left_value: Z) (b_v_left_left: Z) (b_v_left_right: Z)  (PreH1 : (b_v_left_value <= INT_MAX)) (PreH2 : (b_v_left_value >= INT_MIN)) (PreH3 : (b_v_left_key >= INT_MIN)) (PreH4 : (INT_MIN <= b_v_left_key)) (PreH5 : (b_v_left_key <= INT_MAX)) (PreH6 : (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2)))) (PreH7 : (b_v_left <> 0)) (PreH8 : (b_v_right = 0)) (PreH9 : (b_v_key >= x)) (PreH10 : (x >= b_v_key)) (PreH11 : (INT_MIN <= b_v_key)) (PreH12 : (b_v_key <= INT_MAX)) (PreH13 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH14 : (b_v <> 0)) (PreH15 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH16 : (INT_MIN <= x)) (PreH17 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0_2 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0_2 )
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_5 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_partial_solve_wit_1 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  “ (b_v <> 0) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_2 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (b_v_left <> 0) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (b_v_right = 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_left_key: Z) (b_v_left_value: Z) (b_v_left_left: Z) (b_v_left_right: Z)  (PreH1 : (INT_MIN <= b_v_left_key)) (PreH2 : (b_v_left_key <= INT_MAX)) (PreH3 : (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2)))) (PreH4 : (b_v_left <> 0)) (PreH5 : (b_v_right = 0)) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH11 : (b_v <> 0)) (PreH12 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH13 : (INT_MIN <= x)) (PreH14 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0_2 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (INT_MIN <= b_v_left_key) ”
  &&  “ (b_v_left_key <= INT_MAX) ”
  &&  “ (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2))) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (b_v_right = 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0_2 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0_2 )
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (b_v_left = 0) ”
  &&  “ (b_v_right = 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_5 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (b_v_right <> 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (b_v <> 0)) (PreH10 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH11 : (INT_MIN <= x)) (PreH12 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (b_v_right <> 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_6 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right <> 0)) (PreH5 : (b_v_left = 0)) (PreH6 : (b_v_right <> 0)) (PreH7 : (b_v_key >= x)) (PreH8 : (x >= b_v_key)) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH12 : (b_v <> 0)) (PreH13 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH14 : (INT_MIN <= x)) (PreH15 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_7 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (b_v_right <> 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v <> 0)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (b_v_right <> 0) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_partial_solve_wit_8 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z) (l0: tree) (r0: tree) (b_v_key: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (l0_2: tree) (r0_2: tree) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_left <> 0)) (PreH5 : (b_v_right <> 0)) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH11 : (b_v <> 0)) (PreH12 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH13 : (INT_MIN <= x)) (PreH14 : (x <= INT_MAX)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
|--
  “ (b_v <> 0) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)) )
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  (store_ptb b_2 b fa 0 pt0 )
.

Definition Delete_which_implies_wit_1 :=
(
forall (tr: tree) (tr0: tree) (b: Z) (b_v: Z) (fa: Z)  (PreH1 : (b_v <> 0)),
  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b_v: Z) (fa: Z)  (PreH1 : (b_v <> 0)),
  (store_tree b_v fa tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
).

Definition Delete_which_implies_wit_2 :=
(
forall (tr: tree) (tr0: tree) (b: Z) (b_v: Z) (b_v_left: Z)  (PreH1 : (b_v_left <> 0)),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_left_key: Z)  (b_v_left_value: Z)  (b_v_left_left: Z)  (b_v_left_right: Z) ,
  “ (INT_MIN <= b_v_left_key) ”
  &&  “ (b_v_left_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b_v: Z) (b_v_left: Z)  (PreH1 : (b_v_left <> 0)),
  (store_tree b_v_left b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_left_key: Z)  (b_v_left_value: Z)  (b_v_left_left: Z)  (b_v_left_right: Z) ,
  “ (INT_MIN <= b_v_left_key) ”
  &&  “ (b_v_left_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0))) ”
  &&  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0 )
).

Definition Delete_which_implies_wit_3 :=
(
forall (tr: tree) (tr0: tree) (b: Z) (b_v: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b_v: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)),
  (store_tree b_v_right b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
).

Definition Delete_which_implies_wit_4 :=
(
forall (tr: tree) (tr0: tree) (b: Z) (b_v: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)),
  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((b) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
) \/
(
forall (tr: tree) (tr0: tree) (b_v: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)),
  (store_tree b_v_right b_v tr0 )
|--
  EX (l0: tree)  (r0: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
).

Definition Delete_low_level_spec_entail_high_level_spec :=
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
  **  (store_tree b_v_3 0 tr ))
  **
  (  (EX (b_v_4: Z) ,
  ((b) # Ptr  |-> b_v_4)
  **  (store_tree b_v_4 0 (tree_delete (x) (tr)) ))
  -*
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_delete (x) (m)) )))
.

Module Type VC_Correct.

Include bst_fp_Strategy_Correct.

Axiom proof_of_replace_min_safety_wit_1 : replace_min_safety_wit_1.
Axiom proof_of_replace_min_safety_wit_2 : replace_min_safety_wit_2.
Axiom proof_of_replace_min_safety_wit_3 : replace_min_safety_wit_3.
Axiom proof_of_replace_min_entail_wit_1 : replace_min_entail_wit_1.
Axiom proof_of_replace_min_entail_wit_2 : replace_min_entail_wit_2.
Axiom proof_of_replace_min_return_wit_1 : replace_min_return_wit_1.
Axiom proof_of_replace_min_return_wit_2 : replace_min_return_wit_2.
Axiom proof_of_replace_min_partial_solve_wit_1 : replace_min_partial_solve_wit_1.
Axiom proof_of_replace_min_partial_solve_wit_2 : replace_min_partial_solve_wit_2.
Axiom proof_of_replace_min_partial_solve_wit_3 : replace_min_partial_solve_wit_3.
Axiom proof_of_replace_min_partial_solve_wit_4 : replace_min_partial_solve_wit_4.
Axiom proof_of_replace_min_which_implies_wit_1 : replace_min_which_implies_wit_1.
Axiom proof_of_replace_min_which_implies_wit_2 : replace_min_which_implies_wit_2.
Axiom proof_of_Delete_safety_wit_1 : Delete_safety_wit_1.
Axiom proof_of_Delete_safety_wit_2 : Delete_safety_wit_2.
Axiom proof_of_Delete_safety_wit_3 : Delete_safety_wit_3.
Axiom proof_of_Delete_safety_wit_4 : Delete_safety_wit_4.
Axiom proof_of_Delete_safety_wit_5 : Delete_safety_wit_5.
Axiom proof_of_Delete_safety_wit_6 : Delete_safety_wit_6.
Axiom proof_of_Delete_safety_wit_7 : Delete_safety_wit_7.
Axiom proof_of_Delete_safety_wit_8 : Delete_safety_wit_8.
Axiom proof_of_Delete_entail_wit_1 : Delete_entail_wit_1.
Axiom proof_of_Delete_entail_wit_2_1 : Delete_entail_wit_2_1.
Axiom proof_of_Delete_entail_wit_2_2 : Delete_entail_wit_2_2.
Axiom proof_of_Delete_return_wit_1 : Delete_return_wit_1.
Axiom proof_of_Delete_return_wit_2 : Delete_return_wit_2.
Axiom proof_of_Delete_return_wit_3 : Delete_return_wit_3.
Axiom proof_of_Delete_return_wit_4 : Delete_return_wit_4.
Axiom proof_of_Delete_return_wit_5 : Delete_return_wit_5.
Axiom proof_of_Delete_partial_solve_wit_1 : Delete_partial_solve_wit_1.
Axiom proof_of_Delete_partial_solve_wit_2 : Delete_partial_solve_wit_2.
Axiom proof_of_Delete_partial_solve_wit_3 : Delete_partial_solve_wit_3.
Axiom proof_of_Delete_partial_solve_wit_4 : Delete_partial_solve_wit_4.
Axiom proof_of_Delete_partial_solve_wit_5 : Delete_partial_solve_wit_5.
Axiom proof_of_Delete_partial_solve_wit_6 : Delete_partial_solve_wit_6.
Axiom proof_of_Delete_partial_solve_wit_7 : Delete_partial_solve_wit_7.
Axiom proof_of_Delete_partial_solve_wit_8 : Delete_partial_solve_wit_8.
Axiom proof_of_Delete_which_implies_wit_1 : Delete_which_implies_wit_1.
Axiom proof_of_Delete_which_implies_wit_2 : Delete_which_implies_wit_2.
Axiom proof_of_Delete_which_implies_wit_3 : Delete_which_implies_wit_3.
Axiom proof_of_Delete_which_implies_wit_4 : Delete_which_implies_wit_4.
Axiom proof_of_Delete_low_level_spec_entail_high_level_spec : Delete_low_level_spec_entail_high_level_spec.

End VC_Correct.
