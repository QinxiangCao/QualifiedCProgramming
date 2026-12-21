From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_delete_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_delete_c_program_spec.
Import bst_fp_delete_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_fp_lib.
Local Open Scope sac_scope.

(*----- Function replace_min -----*)

Definition replace_min_safety_wit_1 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v: Z) (fa: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (tr = (combine_tree (pt0) (tr0)))) (PreH3 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH4 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH5 : (b_v <> 0)) (PreH6 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))),
  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v fa tr0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition replace_min_safety_wit_2 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (tr = (combine_tree (pt0) (tr0)))) (PreH3 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH4 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH5 : (b_v <> 0)) (PreH6 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition replace_min_safety_wit_3 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (ptr <> 0)) (PreH3 : (tr = (combine_tree (pt0) (tr0)))) (PreH4 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH5 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH6 : (b_v <> 0)) (PreH7 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (b_v_father = fa)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "ptr" ) )) # Ptr  |-> ptr)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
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
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b) # Ptr  |-> b_v_2)
  **  (store_ptb b b ptr ptr pt0 )
  **  (store_tree b_v_2 ptr tr0 )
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
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v: Z) (fa: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (tr = (combine_tree (pt0) (tr0)))) (PreH3 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH4 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH5 : (b_v <> 0)) (PreH6 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v fa tr0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (l0: tree)  (r0: tree)  (b_v_2: Z)  (b_v_key: Z)  (b_v_father: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0_2) (tr0_2))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0_2))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0_2))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (tr0_2))))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr0_2 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0_2 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (b_2: Z) (b_v: Z) (fa: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (tr = (combine_tree (pt0) (tr0)))) (PreH3 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH4 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH5 : (b_v <> 0)) (PreH6 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))),
  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v fa tr0 )
|--
  EX (pt0_2: partial_tree)  (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0_2) ((make_tree (l0) (b_v_key) (b_v_value) (r0))))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) ((make_tree (l0) (b_v_key) (b_v_value) (r0))))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) ((make_tree (l0) (b_v_key) (b_v_value) (r0))))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min ((make_tree (l0) (b_v_key) (b_v_value) (r0))))))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
).

Definition replace_min_entail_wit_3 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (ptr <> 0)) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr1: tree)  (l1: tree)  (tr0_2: tree)  (l0_2: tree)  (r0_2: tree)  (b_v_2: Z)  (b_v_left_2: Z)  (b_v_key_2: Z)  (b_v_father_2: Z)  (b_v_value_2: Z)  (b_v_right_2: Z)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_father: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0_2) (tr1))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr1))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr1))) ”
  &&  “ (b_v = b_v_2) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ (b_v_left_2 = 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (tr1))))) ”
  &&  “ (INT_MIN <= b_v_key_2) ”
  &&  “ (b_v_key_2 <= INT_MAX) ”
  &&  “ (b_v_father_2 = fa) ”
  &&  “ (tr1 = (make_tree (l1) (b_v_key_2) (b_v_value_2) (tr0_2))) ”
  &&  “ (b_v_right_2 <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0_2 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ”
  &&  “ (b_v_right_father = b_v_2) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value_2)
  **  (store_ptb b_2 b fa ptr pt0_2 )
  **  (store_tree b_v_left_2 b_v_2 l1 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_2)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_right_father)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right_2 l0_2 )
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right_2 r0_2 )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (ptr <> 0)) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (l1: tree)  (l0_2: tree)  (r0_2: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (b_v_left = 0) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0_2) ((make_tree (l1) (b_v_key) (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))))))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) ((make_tree (l1) (b_v_key) (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))))))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) ((make_tree (l1) (b_v_key) (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))))))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min ((make_tree (l1) (b_v_key) (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))))))))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  (store_ptb b_2 b fa ptr pt0_2 )
  **  (store_tree 0 b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
).

Definition replace_min_entail_wit_4 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (ptr <> 0)) (PreH3 : (tr = (combine_tree (pt0) (tr0)))) (PreH4 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH5 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH6 : (b_v <> 0)) (PreH7 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (b_v_father = fa)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0_2) (tr0_2))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0_2))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0_2))) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (tr0_2))))) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left") b b_v ptr pt0_2 )
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_left <> 0)) (PreH5 : (ptr <> 0)) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v <> 0)) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (INT_MIN <= b_v_key)) (PreH12 : (b_v_key <= INT_MAX)) (PreH13 : (b_v_father = fa)) (PreH14 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree) ,
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0_2) (l0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (l0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (l0))) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (l0))))) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left") b b_v ptr pt0_2 )
).

Definition replace_min_return_wit_1 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_left: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_father: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (tr = (combine_tree (pt0) (tr1)))) (PreH3 : ((min_key (k) (tr)) = (min_key (k) (tr1)))) (PreH4 : ((min_value (v) (tr)) = (min_value (v) (tr1)))) (PreH5 : (to_free = b_v)) (PreH6 : (b_v <> 0)) (PreH7 : (b_v_left = 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr1)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH13 : (b_v_right <> 0)) (PreH14 : (INT_MIN <= b_v_right_key)) (PreH15 : (b_v_right_key <= INT_MAX)) (PreH16 : (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0)))) (PreH17 : (b_v_right_father = b_v)),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
|--
  EX (ptr_key: Z)  (ptr_value: Z)  (b_v_2: Z) ,
  “ (ptr_key = (min_key (k) (tr))) ”
  &&  “ (ptr_value = (min_value (v) (tr))) ”
  &&  “ (INT_MIN <= ptr_key) ”
  &&  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 ptr (delete_min (tr)) )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_left: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_father: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (b_v_right_value <= INT_MAX)) (PreH2 : (b_v_right_value >= INT_MIN)) (PreH3 : (b_v_right_key >= INT_MIN)) (PreH4 : (ptr <> 0)) (PreH5 : (tr = (combine_tree (pt0) (tr1)))) (PreH6 : ((min_key (k) (tr)) = (min_key (k) (tr1)))) (PreH7 : ((min_value (v) (tr)) = (min_value (v) (tr1)))) (PreH8 : (to_free = b_v)) (PreH9 : (b_v <> 0)) (PreH10 : (b_v_left = 0)) (PreH11 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr1)))))) (PreH12 : (INT_MIN <= b_v_key)) (PreH13 : (b_v_key <= INT_MAX)) (PreH14 : (b_v_father = fa)) (PreH15 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH16 : (b_v_right <> 0)) (PreH17 : (INT_MIN <= b_v_right_key)) (PreH18 : (b_v_right_key <= INT_MAX)) (PreH19 : (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0)))) (PreH20 : (b_v_right_father = b_v)),
  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
|--
  EX (b_v_2: Z) ,
  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (INT_MIN <= (min_key (k) (tr))) ”
  &&  “ ((min_key (k) (tr)) <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 ptr (delete_min (tr)) )
).

Definition replace_min_return_wit_2 :=
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (ptr <> 0)) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (ptr_key: Z)  (ptr_value: Z)  (b_v_2: Z) ,
  “ (ptr_key = (min_key (k) (tr))) ”
  &&  “ (ptr_value = (min_value (v) (tr))) ”
  &&  “ (INT_MIN <= ptr_key) ”
  &&  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 ptr (delete_min (tr)) )
) \/
(
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (ptr <> 0)) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (b_v_2: Z) ,
  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (b_v_value = (min_value (v) (tr))) ”
  &&  “ (b_v_key = (min_key (k) (tr))) ”
  &&  “ (INT_MIN <= (min_key (k) (tr))) ”
  &&  “ ((min_key (k) (tr)) <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 ptr (delete_min (tr)) )
).

Definition replace_min_partial_solve_wit_1 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_left: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z) (b_v_right_key: Z) (b_v_right_value: Z) (b_v_right_father: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (ptr <> 0)) (PreH2 : (tr = (combine_tree (pt0) (tr1)))) (PreH3 : ((min_key (k) (tr)) = (min_key (k) (tr1)))) (PreH4 : ((min_value (v) (tr)) = (min_value (v) (tr1)))) (PreH5 : (to_free = b_v)) (PreH6 : (b_v <> 0)) (PreH7 : (b_v_left = 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr1)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH13 : (b_v_right <> 0)) (PreH14 : (INT_MIN <= b_v_right_key)) (PreH15 : (b_v_right_key <= INT_MAX)) (PreH16 : (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0)))) (PreH17 : (b_v_right_father = b_v)),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
|--
  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0) (tr1))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr1))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr1))) ”
  &&  “ (to_free = b_v) ”
  &&  “ (b_v <> 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr1))))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0))) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  “ (b_v_right_father = b_v) ”
  &&  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> 0)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
.

Definition replace_min_partial_solve_wit_2 :=
forall (tr: tree) (k: Z) (v: Z) (b: Z) (ptr: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (ptr <> 0)) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v <> 0)) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (b_v_right = 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (ptr <> 0) ”
  &&  “ (tr = (combine_tree (pt0) (tr0))) ”
  &&  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ”
  &&  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa ptr pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
.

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
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Delete_safety_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_key >= x)) (PreH2 : (x >= b_v_key)) (PreH3 : (b_v <> 0)) (PreH4 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (b_v_father = fa)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_5 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : (b_v <> 0)) (PreH5 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (b_v_father = fa)) (PreH9 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_6 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : (b_v <> 0)) (PreH5 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (b_v_father = fa)) (PreH9 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_7 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right <> 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Delete_safety_wit_8 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right = 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (b_v_right <> 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (b_v <> 0)) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (b_v_father = fa)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((( &( "to_free" ) )) # Ptr  |-> b_v)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "b" ) )) # Ptr  |-> b_2)
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((( &( "fa" ) )) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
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

Definition Delete_entail_wit_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (l0: tree)  (r0: tree)  (b_v_2: Z)  (b_v_key: Z)  (b_v_father: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (b_v_2 <> 0) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr0_2 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0_2 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v_2 l0 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v_2 r0 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v <> 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v fa tr0 )
|--
  EX (pt0_2: partial_tree)  (l0: tree)  (r0: tree)  (b_v_key: Z)  (b_v_value: Z)  (b_v_left: Z)  (b_v_right: Z) ,
  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) ((make_tree (l0) (b_v_key) (b_v_value) (r0)))))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
).

Definition Delete_entail_wit_3 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr1: tree)  (tr0_2: tree)  (r1: tree)  (l0_2: tree)  (r0_2: tree)  (b_v_2: Z)  (b_v_right_2: Z)  (b_v_key_2: Z)  (b_v_father_2: Z)  (b_v_value_2: Z)  (b_v_left_2: Z)  (b_v_left_key: Z)  (b_v_left_father: Z)  (b_v_left_value: Z)  (b_v_left_left: Z)  (b_v_left_right: Z) ,
  “ (b_v = b_v_2) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ (b_v_right_2 = 0) ”
  &&  “ (b_v_key_2 >= x) ”
  &&  “ (x >= b_v_key_2) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key_2) ”
  &&  “ (b_v_key_2 <= INT_MAX) ”
  &&  “ (b_v_father_2 = fa) ”
  &&  “ (tr1 = (make_tree (tr0_2) (b_v_key_2) (b_v_value_2) (r1))) ”
  &&  “ (b_v_left_2 <> 0) ”
  &&  “ (INT_MIN <= b_v_left_key) ”
  &&  “ (b_v_left_key <= INT_MAX) ”
  &&  “ (b_v_left_father = b_v_2) ”
  &&  “ (tr0_2 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2))) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value_2)
  **  (store_ptb b_2 b fa 0 pt0_2 )
  **  (store_tree b_v_right_2 b_v_2 r1 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_2)
  **  ((&(((RE_const (b_v_left_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_left_father)
  **  ((&(((RE_const (b_v_left_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left_2 l0_2 )
  **  ((&(((RE_const (b_v_left_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left_2 r0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (r1: tree)  (l0_2: tree)  (r0_2: tree)  (b_v_left_key: Z)  (b_v_left_value: Z)  (b_v_left_left: Z)  (b_v_left_right: Z) ,
  “ (b_v_right = 0) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (b_v <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) ((make_tree ((make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2))) (b_v_key) (b_v_value) (r1)))))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (INT_MIN <= b_v_left_key) ”
  &&  “ (b_v_left_key <= INT_MAX) ”
  &&  (store_ptb b_2 b fa 0 pt0_2 )
  **  (store_tree 0 b_v r1 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0_2 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0_2 )
).

Definition Delete_entail_wit_4 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (b_v_right <> 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (b_v <> 0)) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (b_v_father = fa)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr1: tree)  (l1: tree)  (tr0_2: tree)  (l0_2: tree)  (r0_2: tree)  (b_v_2: Z)  (b_v_left_2: Z)  (b_v_key_2: Z)  (b_v_father_2: Z)  (b_v_value_2: Z)  (b_v_right_2: Z)  (b_v_right_key: Z)  (b_v_right_father: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (b_v = b_v_2) ”
  &&  “ (b_v_2 <> 0) ”
  &&  “ (b_v_left_2 = 0) ”
  &&  “ (b_v_key_2 >= x) ”
  &&  “ (x >= b_v_key_2) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key_2) ”
  &&  “ (b_v_key_2 <= INT_MAX) ”
  &&  “ (b_v_father_2 = fa) ”
  &&  “ (tr1 = (make_tree (l1) (b_v_key_2) (b_v_value_2) (tr0_2))) ”
  &&  “ (b_v_right_2 <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (b_v_right_father = b_v_2) ”
  &&  “ (tr0_2 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value_2)
  **  (store_ptb b_2 b fa 0 pt0_2 )
  **  (store_tree b_v_left_2 b_v_2 l1 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_2)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_right_father)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right_2 l0_2 )
  **  ((&(((RE_const (b_v_right_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right_2 r0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_right <> 0)) (PreH2 : (b_v_left = 0)) (PreH3 : (b_v_right <> 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (b_v <> 0)) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (b_v_father = fa)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (l1: tree)  (l0_2: tree)  (r0_2: tree)  (b_v_right_key: Z)  (b_v_right_value: Z)  (b_v_right_left: Z)  (b_v_right_right: Z) ,
  “ (b_v_left = 0) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (b_v <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) ((make_tree (l1) (b_v_key) (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  (store_ptb b_2 b fa 0 pt0_2 )
  **  (store_tree 0 b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0_2 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0_2 )
).

Definition Delete_entail_wit_5 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (b_v_right <> 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr1: tree)  (l1: tree)  (tr0_2: tree)  (l1_left: tree)  (l1_key: Z)  (l1_value: Z)  (l1_right: tree)  (tr0_left: tree)  (tr0_key: Z)  (tr0_value: Z)  (tr0_right: tree)  (b_v_2: Z)  (b_v_key_2: Z)  (b_v_father_2: Z)  (b_v_value_2: Z)  (b_v_left_2: Z)  (b_v_right_2: Z) ,
  “ (b_v_2 <> 0) ”
  &&  “ (b_v_key_2 >= x) ”
  &&  “ (x >= b_v_key_2) ”
  &&  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key_2) ”
  &&  “ (b_v_key_2 <= INT_MAX) ”
  &&  “ (b_v_father_2 = fa) ”
  &&  “ (tr1 = (make_tree (l1) (b_v_key_2) (b_v_value_2) (tr0_2))) ”
  &&  “ (l1 = (make_tree (l1_left) (l1_key) (l1_value) (l1_right))) ”
  &&  “ (tr0_2 = (make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right))) ”
  &&  “ (b_v_left_2 <> 0) ”
  &&  “ (b_v_right_2 <> 0) ”
  &&  ((b_2) # Ptr  |-> b_v_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father_2)
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value_2)
  **  (store_ptb b_2 b fa 0 pt0_2 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_2)
  **  (store_tree b_v_left_2 b_v_2 l1 )
  **  ((&(((RE_const (b_v_2) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_2)
  **  (store_tree b_v_right_2 b_v_2 tr0_2 )
) \/
(
forall (tr: tree) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left <> 0)) (PreH2 : (b_v_right <> 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  TT && emp 
|--
  EX (pt0_2: partial_tree)  (l1_left: tree)  (l1_key: Z)  (l1_value: Z)  (l1_right: tree)  (tr0_left: tree)  (tr0_key: Z)  (tr0_value: Z)  (tr0_right: tree) ,
  “ (l0 = (make_tree (l1_left) (l1_key) (l1_value) (l1_right))) ”
  &&  “ (r0 = (make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right))) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) ((make_tree ((make_tree (l1_left) (l1_key) (l1_value) (l1_right))) (b_v_key) (b_v_value) ((make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right)))))))) = (tree_delete (x) (tr))) ”
  &&  emp
).

Definition Delete_entail_wit_6_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (x < b_v_key)) (PreH2 : (b_v <> 0)) (PreH3 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH4 : (INT_MIN <= b_v_key)) (PreH5 : (b_v_key <= INT_MAX)) (PreH6 : (b_v_father = fa)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left") b b_v 0 pt0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (x < b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (l0)))) = (tree_delete (x) (tr))) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left") b b_v 0 pt0_2 )
).

Definition Delete_entail_wit_6_2 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_key < x)) (PreH2 : (x >= b_v_key)) (PreH3 : (b_v <> 0)) (PreH4 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (b_v_father = fa)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  EX (pt0_2: partial_tree)  (tr0_2: tree)  (b_v_2: Z) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right") b b_v 0 pt0_2 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v tr0_2 )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z)  (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key < x)) (PreH5 : (x >= b_v_key)) (PreH6 : (b_v <> 0)) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (b_v_father = fa)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
|--
  EX (pt0_2: partial_tree) ,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (r0)))) = (tree_delete (x) (tr))) ”
  &&  (store_ptb &(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right") b b_v 0 pt0_2 )
).

Definition Delete_return_wit_1 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))),
  (store_ptb b_2 b fa 0 pt0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  (store_tree b_v fa tr0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (fa: Z) (b_2: Z) (b_v: Z)  (PreH1 : (b_v = 0)) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))),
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
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l1_left: tree) (l1_key: Z) (l1_value: Z) (l1_right: tree) (tr0_left: tree) (tr0_key: Z) (tr0_value: Z) (tr0_right: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (ptr_key: Z) (ptr_value: Z) (b_v_2: Z)  (PreH1 : (ptr_key = (min_key (b_v_key) (tr0)))) (PreH2 : (ptr_value = (min_value (b_v_value) (tr0)))) (PreH3 : (INT_MIN <= ptr_key)) (PreH4 : (ptr_key <= INT_MAX)) (PreH5 : (b_v <> 0)) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (b_v_father = fa)) (PreH12 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH13 : (l1 = (make_tree (l1_left) (l1_key) (l1_value) (l1_right)))) (PreH14 : (tr0 = (make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right)))) (PreH15 : (b_v_left <> 0)) (PreH16 : (b_v_right <> 0)),
  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v (delete_min (tr0)) )
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l1 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l1_left: tree) (l1_key: Z) (l1_value: Z) (l1_right: tree) (tr0_left: tree) (tr0_key: Z) (tr0_value: Z) (tr0_right: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z) (ptr_key: Z) (ptr_value: Z) (b_v_2: Z)  (PreH1 : (ptr_value <= INT_MAX)) (PreH2 : (ptr_value >= INT_MIN)) (PreH3 : (ptr_key >= INT_MIN)) (PreH4 : (ptr_key = (min_key (b_v_key) (tr0)))) (PreH5 : (ptr_value = (min_value (b_v_value) (tr0)))) (PreH6 : (INT_MIN <= ptr_key)) (PreH7 : (ptr_key <= INT_MAX)) (PreH8 : (b_v <> 0)) (PreH9 : (b_v_key >= x)) (PreH10 : (x >= b_v_key)) (PreH11 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH12 : (INT_MIN <= b_v_key)) (PreH13 : (b_v_key <= INT_MAX)) (PreH14 : (b_v_father = fa)) (PreH15 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH16 : (l1 = (make_tree (l1_left) (l1_key) (l1_value) (l1_right)))) (PreH17 : (tr0 = (make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right)))) (PreH18 : (b_v_left <> 0)) (PreH19 : (b_v_right <> 0)),
  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 b_v (delete_min (tr0)) )
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l1 )
|--
  EX (b_v_3: Z) ,
  ((b) # Ptr  |-> b_v_3)
  **  (store_tree b_v_3 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_3 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_left: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z) (b_v_right_key: Z) (b_v_right_father: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (to_free = b_v)) (PreH2 : (b_v <> 0)) (PreH3 : (b_v_left = 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH11 : (b_v_right <> 0)) (PreH12 : (INT_MIN <= b_v_right_key)) (PreH13 : (b_v_right_key <= INT_MAX)) (PreH14 : (b_v_right_father = b_v)) (PreH15 : (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_left: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z) (b_v_right_key: Z) (b_v_right_father: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (b_v_right_value <= INT_MAX)) (PreH2 : (b_v_right_value >= INT_MIN)) (PreH3 : (b_v_right_key >= INT_MIN)) (PreH4 : (to_free = b_v)) (PreH5 : (b_v <> 0)) (PreH6 : (b_v_left = 0)) (PreH7 : (b_v_key >= x)) (PreH8 : (x >= b_v_key)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= b_v_key)) (PreH11 : (b_v_key <= INT_MAX)) (PreH12 : (b_v_father = fa)) (PreH13 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH14 : (b_v_right <> 0)) (PreH15 : (INT_MIN <= b_v_right_key)) (PreH16 : (b_v_right_key <= INT_MAX)) (PreH17 : (b_v_right_father = b_v)) (PreH18 : (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_4 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (tr0: tree) (r1: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_right: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_left_key: Z) (b_v_left_father: Z) (b_v_left_value: Z) (b_v_left_left: Z) (b_v_left_right: Z)  (PreH1 : (to_free = b_v)) (PreH2 : (b_v <> 0)) (PreH3 : (b_v_right = 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr1 = (make_tree (tr0) (b_v_key) (b_v_value) (r1)))) (PreH11 : (b_v_left <> 0)) (PreH12 : (INT_MIN <= b_v_left_key)) (PreH13 : (b_v_left_key <= INT_MAX)) (PreH14 : (b_v_left_father = b_v)) (PreH15 : (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_left)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_right b_v r1 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (tr0: tree) (r1: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_right: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_left_key: Z) (b_v_left_father: Z) (b_v_left_value: Z) (b_v_left_left: Z) (b_v_left_right: Z)  (PreH1 : (b_v_left_value <= INT_MAX)) (PreH2 : (b_v_left_value >= INT_MIN)) (PreH3 : (b_v_left_key >= INT_MIN)) (PreH4 : (to_free = b_v)) (PreH5 : (b_v <> 0)) (PreH6 : (b_v_right = 0)) (PreH7 : (b_v_key >= x)) (PreH8 : (x >= b_v_key)) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= b_v_key)) (PreH11 : (b_v_key <= INT_MAX)) (PreH12 : (b_v_father = fa)) (PreH13 : (tr1 = (make_tree (tr0) (b_v_key) (b_v_value) (r1)))) (PreH14 : (b_v_left <> 0)) (PreH15 : (INT_MIN <= b_v_left_key)) (PreH16 : (b_v_left_key <= INT_MAX)) (PreH17 : (b_v_left_father = b_v)) (PreH18 : (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_left)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_right b_v r1 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_return_wit_5 :=
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_left)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
) \/
(
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_left)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
|--
  EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )
).

Definition Delete_partial_solve_wit_1 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (tr0: tree) (r1: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_right: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_left_key: Z) (b_v_left_father: Z) (b_v_left_value: Z) (b_v_left_left: Z) (b_v_left_right: Z)  (PreH1 : (to_free = b_v)) (PreH2 : (b_v <> 0)) (PreH3 : (b_v_right = 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr1 = (make_tree (tr0) (b_v_key) (b_v_value) (r1)))) (PreH11 : (b_v_left <> 0)) (PreH12 : (INT_MIN <= b_v_left_key)) (PreH13 : (b_v_left_key <= INT_MAX)) (PreH14 : (b_v_left_father = b_v)) (PreH15 : (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_right b_v r1 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0 )
|--
  “ (to_free = b_v) ”
  &&  “ (b_v <> 0) ”
  &&  “ (b_v_right = 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr1 = (make_tree (tr0) (b_v_key) (b_v_value) (r1))) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (INT_MIN <= b_v_left_key) ”
  &&  “ (b_v_left_key <= INT_MAX) ”
  &&  “ (b_v_left_father = b_v) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0))) ”
  &&  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> 0)
  **  ((b_2) # Ptr  |-> b_v_left)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_right b_v r1 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_left_key)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_left_value)
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left_left)
  **  (store_tree b_v_left_left b_v_left l0 )
  **  ((&(((RE_const (b_v_left) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_left_right)
  **  (store_tree b_v_left_right b_v_left r0 )
.

Definition Delete_partial_solve_wit_2 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr0: tree) (l0: tree) (r0: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v_left = 0)) (PreH2 : (b_v_right = 0)) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (b_v <> 0)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v r0 )
|--
  “ (b_v_left = 0) ”
  &&  “ (b_v_right = 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ (b_v <> 0) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_left)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l0 )
  **  (store_tree b_v_right b_v r0 )
.

Definition Delete_partial_solve_wit_3 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l0: tree) (r0: tree) (to_free: Z) (b_2: Z) (b_v: Z) (b_v_left: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_right: Z) (b_v_right_key: Z) (b_v_right_father: Z) (b_v_right_value: Z) (b_v_right_left: Z) (b_v_right_right: Z)  (PreH1 : (to_free = b_v)) (PreH2 : (b_v <> 0)) (PreH3 : (b_v_left = 0)) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= b_v_key)) (PreH8 : (b_v_key <= INT_MAX)) (PreH9 : (b_v_father = fa)) (PreH10 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH11 : (b_v_right <> 0)) (PreH12 : (INT_MIN <= b_v_right_key)) (PreH13 : (b_v_right_key <= INT_MAX)) (PreH14 : (b_v_right_father = b_v)) (PreH15 : (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0)))),
  ((b_2) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
|--
  “ (to_free = b_v) ”
  &&  “ (b_v <> 0) ”
  &&  “ (b_v_left = 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0))) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (INT_MIN <= b_v_right_key) ”
  &&  “ (b_v_right_key <= INT_MAX) ”
  &&  “ (b_v_right_father = b_v) ”
  &&  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> 0)
  **  ((&(((RE_const (to_free) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  ((b_2) # Ptr  |-> b_v_right)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_right_key)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> fa)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_right_value)
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_right_left)
  **  (store_tree b_v_right_left b_v_right l0 )
  **  ((&(((RE_const (b_v_right) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right_right)
  **  (store_tree b_v_right_right b_v_right r0 )
.

Definition Delete_partial_solve_wit_4 :=
forall (tr: tree) (b: Z) (x: Z) (pt0: partial_tree) (tr1: tree) (l1: tree) (tr0: tree) (l1_left: tree) (l1_key: Z) (l1_value: Z) (l1_right: tree) (tr0_left: tree) (tr0_key: Z) (tr0_value: Z) (tr0_right: tree) (b_2: Z) (b_v: Z) (b_v_key: Z) (b_v_father: Z) (fa: Z) (b_v_value: Z) (b_v_left: Z) (b_v_right: Z)  (PreH1 : (b_v <> 0)) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr)))) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (b_v_father = fa)) (PreH8 : (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0)))) (PreH9 : (l1 = (make_tree (l1_left) (l1_key) (l1_value) (l1_right)))) (PreH10 : (tr0 = (make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right)))) (PreH11 : (b_v_left <> 0)) (PreH12 : (b_v_right <> 0)),
  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l1 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v tr0 )
|--
  “ (b_v <> 0) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_right <> 0) ”
  &&  “ (b_v <> 0) ”
  &&  “ (b_v_key >= x) ”
  &&  “ (x >= b_v_key) ”
  &&  “ ((combine_tree (pt0) ((tree_delete (x) (tr1)))) = (tree_delete (x) (tr))) ”
  &&  “ (INT_MIN <= b_v_key) ”
  &&  “ (b_v_key <= INT_MAX) ”
  &&  “ (b_v_father = fa) ”
  &&  “ (tr1 = (make_tree (l1) (b_v_key) (b_v_value) (tr0))) ”
  &&  “ (l1 = (make_tree (l1_left) (l1_key) (l1_value) (l1_right))) ”
  &&  “ (tr0 = (make_tree (tr0_left) (tr0_key) (tr0_value) (tr0_right))) ”
  &&  “ (b_v_left <> 0) ”
  &&  “ (b_v_right <> 0) ”
  &&  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> b_v_key)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> b_v_value)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> b_v_right)
  **  (store_tree b_v_right b_v tr0 )
  **  ((b_2) # Ptr  |-> b_v)
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> b_v_father)
  **  (store_ptb b_2 b fa 0 pt0 )
  **  ((&(((RE_const (b_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> b_v_left)
  **  (store_tree b_v_left b_v l1 )
.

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
Axiom proof_of_replace_min_entail_wit_3 : replace_min_entail_wit_3.
Axiom proof_of_replace_min_entail_wit_4 : replace_min_entail_wit_4.
Axiom proof_of_replace_min_return_wit_1 : replace_min_return_wit_1.
Axiom proof_of_replace_min_return_wit_2 : replace_min_return_wit_2.
Axiom proof_of_replace_min_partial_solve_wit_1 : replace_min_partial_solve_wit_1.
Axiom proof_of_replace_min_partial_solve_wit_2 : replace_min_partial_solve_wit_2.
Axiom proof_of_Delete_safety_wit_1 : Delete_safety_wit_1.
Axiom proof_of_Delete_safety_wit_2 : Delete_safety_wit_2.
Axiom proof_of_Delete_safety_wit_3 : Delete_safety_wit_3.
Axiom proof_of_Delete_safety_wit_4 : Delete_safety_wit_4.
Axiom proof_of_Delete_safety_wit_5 : Delete_safety_wit_5.
Axiom proof_of_Delete_safety_wit_6 : Delete_safety_wit_6.
Axiom proof_of_Delete_safety_wit_7 : Delete_safety_wit_7.
Axiom proof_of_Delete_safety_wit_8 : Delete_safety_wit_8.
Axiom proof_of_Delete_entail_wit_1 : Delete_entail_wit_1.
Axiom proof_of_Delete_entail_wit_2 : Delete_entail_wit_2.
Axiom proof_of_Delete_entail_wit_3 : Delete_entail_wit_3.
Axiom proof_of_Delete_entail_wit_4 : Delete_entail_wit_4.
Axiom proof_of_Delete_entail_wit_5 : Delete_entail_wit_5.
Axiom proof_of_Delete_entail_wit_6_1 : Delete_entail_wit_6_1.
Axiom proof_of_Delete_entail_wit_6_2 : Delete_entail_wit_6_2.
Axiom proof_of_Delete_return_wit_1 : Delete_return_wit_1.
Axiom proof_of_Delete_return_wit_2 : Delete_return_wit_2.
Axiom proof_of_Delete_return_wit_3 : Delete_return_wit_3.
Axiom proof_of_Delete_return_wit_4 : Delete_return_wit_4.
Axiom proof_of_Delete_return_wit_5 : Delete_return_wit_5.
Axiom proof_of_Delete_partial_solve_wit_1 : Delete_partial_solve_wit_1.
Axiom proof_of_Delete_partial_solve_wit_2 : Delete_partial_solve_wit_2.
Axiom proof_of_Delete_partial_solve_wit_3 : Delete_partial_solve_wit_3.
Axiom proof_of_Delete_partial_solve_wit_4 : Delete_partial_solve_wit_4.
Axiom proof_of_Delete_low_level_spec_entail_high_level_spec : Delete_low_level_spec_entail_high_level_spec.

End VC_Correct.
