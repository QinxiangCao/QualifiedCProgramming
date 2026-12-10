From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Local Open Scope sac.

Module Specs.
Module pqdk_pop.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_out), (_ as key_out))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_out), (_ as key_out))))))) (_ : unit) =>
  (EX (popped: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped))) ”
  &&  “ (data_out_v = (item_data (popped))) ”
  &&  “ (partial_map_minimum M_before popped ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) )))
  F.
End pqdk_pop.
Module pqdk_update_or_push.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) =>
  (“ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_update_or_add_pre M_before data_x key_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) (_ : unit) =>
  (EX (n_after: Z) ,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x ) ”
  &&  ((size) # Int  |-> n_after)
  **  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after )))
  F.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) (_ : unit) =>
  (((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )))
  F.
End pqdk_decrease_key.
Module pqdk_push.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) =>
  (“ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) (_ : unit) =>
  (((size) # Int  |-> (n + 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )))
  F.
End pqdk_push.
Module pqdk_sift_down.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M: partial_map),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) =>
  (“ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  (store_sift_down key data pos data_bound capacity M n idx )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) (_ : unit) =>
  ((store_heap key data pos data_bound capacity M n )))
  F.
End pqdk_sift_down.
Module pqdk_sift_up.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M: partial_map),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) =>
  (“ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  (store_sift_up key data pos data_bound capacity M n idx )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) (_ : unit) =>
  ((store_heap key data pos data_bound capacity M n )))
  F.
End pqdk_sift_up.
End Specs.

Module FnPtrSpec.
Module pqdk_pop.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_pop" ) ) Specs.pqdk_pop.default.
End pqdk_pop.
Module pqdk_update_or_push.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_update_or_push" ) ) Specs.pqdk_update_or_push.default.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_decrease_key" ) ) Specs.pqdk_decrease_key.default.
End pqdk_decrease_key.
Module pqdk_push.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_push" ) ) Specs.pqdk_push.default.
End pqdk_push.
Module pqdk_sift_down.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_sift_down" ) ) Specs.pqdk_sift_down.default.
End pqdk_sift_down.
Module pqdk_sift_up.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_sift_up" ) ) Specs.pqdk_sift_up.default.
End pqdk_sift_up.
End FnPtrSpec.

(*----- Function pqdk_sift_up -----*)

Definition pqdk_sift_up_safety_wit_1 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= child)) (PreH4 : (child < n)) (PreH5 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_sift_up_safety_wit_2 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (((child - 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition pqdk_sift_up_safety_wit_3 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((child - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (child - 1 )) ”
.

Definition pqdk_sift_up_safety_wit_4 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_sift_up_safety_wit_5 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pqdk_sift_up_entail_wit_1 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z)  (PreH1 : (0 <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)),
  (store_sift_up key data pos data_bound capacity M n idx )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n idx ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z)  (PreH1 : (0 <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)),
  (store_sift_up key data pos data_bound capacity M n idx )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n idx ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
).

Definition pqdk_sift_up_entail_wit_2 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) < n) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (SiftUpState M key_values_2 data_values_2 pos_values_2 data_bound n child ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  TT && emp 
|--
  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (((child - 1 ) ÷ 2 ) < n) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  emp
).

Definition pqdk_sift_up_entail_wit_2_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (((child - 1 ) ÷ 2 ) = (heap_parent (child)))
.

Definition pqdk_sift_up_entail_wit_2_split_goal_2 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (((child - 1 ) ÷ 2 ) < n)
.

Definition pqdk_sift_up_entail_wit_2_split_goal_3 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (((child - 1 ) ÷ 2 ) < child)
.

Definition pqdk_sift_up_entail_wit_2_split_goal_4 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (0 <= ((child - 1 ) ÷ 2 ))
.

Definition pqdk_sift_up_entail_wit_3 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values_2 0) > (Znth child key_values_2 0)) ”
  &&  “ ((Znth parent key_values 0) = (Znth parent key_values_2 0)) ”
  &&  “ ((Znth parent data_values 0) = (Znth parent data_values_2 0)) ”
  &&  “ (0 <= (Znth parent data_values_2 0)) ”
  &&  “ ((Znth parent data_values_2 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values_2 0)) ”
  &&  “ ((Znth child data_values_2 0) < data_bound) ”
  &&  “ (SiftUpState M key_values_2 data_values_2 pos_values_2 data_bound n child ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  TT && emp 
|--
  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  emp
).

Definition pqdk_sift_up_entail_wit_3_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((Znth child data_values 0) < data_bound)
.

Definition pqdk_sift_up_entail_wit_3_split_goal_2 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (0 <= (Znth child data_values 0))
.

Definition pqdk_sift_up_entail_wit_3_split_goal_3 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  ((Znth parent data_values 0) < data_bound)
.

Definition pqdk_sift_up_entail_wit_3_split_goal_4 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (0 <= (Znth parent data_values 0))
.

Definition pqdk_sift_up_entail_wit_4 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full data n ((@replace_Znth Z) (child) (tmp_data) (((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)))) )
  **  (IntArray.full key n ((@replace_Znth Z) (child) (tmp_key) (((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)))) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < n) ”
  &&  “ (SiftUpState M key_values_2 data_values_2 pos_values_2 data_bound n parent ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  TT && emp 
|--
  “ (SiftUpState M ((@replace_Znth Z) (child) (tmp_key) (((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)))) ((@replace_Znth Z) (child) (tmp_data) (((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)))) ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) (tmp_data) (child) (pos_values)))) data_bound n parent ) ”
  &&  emp
).

Definition pqdk_sift_up_entail_wit_4_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (SiftUpState M ((@replace_Znth Z) (child) (tmp_key) (((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)))) ((@replace_Znth Z) (child) (tmp_data) (((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)))) ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) (tmp_data) (child) (pos_values)))) data_bound n parent )
.

Definition pqdk_sift_up_return_wit_1 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
).

Definition pqdk_sift_up_return_wit_1_split_goal_spatial :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child < n)) (PreH6 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
.

Definition pqdk_sift_up_return_wit_2 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) <= (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) <= (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
).

Definition pqdk_sift_up_return_wit_2_split_goal_spatial :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) <= (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
.

Definition pqdk_sift_up_partial_solve_wit_1 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |-> (Znth parent key_values 0))
  **  (IntArray.missing_i key parent 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_up_partial_solve_wit_2 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child key_values 0))
  **  (IntArray.missing_i key child 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_up_partial_solve_wit_3 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |-> (Znth parent key_values 0))
  **  (IntArray.missing_i key parent 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_up_partial_solve_wit_4 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child < n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent < n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |-> (Znth parent data_values 0))
  **  (IntArray.missing_i data parent 0 n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_up_partial_solve_wit_5 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |-> (Znth parent data_values 0))
  **  (IntArray.missing_i data parent 0 n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_up_partial_solve_wit_6 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((pos + ((Znth parent data_values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos (Znth parent data_values 0) 0 data_bound pos_values )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_7 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |-> (Znth child data_values 0))
  **  (IntArray.missing_i data child 0 n data_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)) )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_8 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full data n data_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)) )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((pos + ((Znth child data_values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos (Znth child data_values 0) 0 data_bound ((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_9 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child key_values 0))
  **  (IntArray.missing_i key child 0 n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_10 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key parent 0 n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_11 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n ((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |-> (Znth child data_values 0))
  **  (IntArray.missing_i data child 0 n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_12 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data parent 0 n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_13 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full data n ((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key child 0 n ((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)) )
  **  (IntArray.full data n ((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_up_partial_solve_wit_14 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (child: Z) (parent: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child < n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent < n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_values 0) > (Znth child key_values 0))) (PreH10 : (tmp_key = (Znth parent key_values 0))) (PreH11 : (tmp_data = (Znth parent data_values 0))) (PreH12 : (0 <= (Znth parent data_values 0))) (PreH13 : ((Znth parent data_values 0) < data_bound)) (PreH14 : (0 <= (Znth child data_values 0))) (PreH15 : ((Znth child data_values 0) < data_bound)) (PreH16 : (SiftUpState M key_values data_values pos_values data_bound n child )),
  (IntArray.full key n ((@replace_Znth Z) (child) (tmp_key) (((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)))) )
  **  (IntArray.full data n ((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent < n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_values 0) > (Znth child key_values 0)) ”
  &&  “ (tmp_key = (Znth parent key_values 0)) ”
  &&  “ (tmp_data = (Znth parent data_values 0)) ”
  &&  “ (0 <= (Znth parent data_values 0)) ”
  &&  “ ((Znth parent data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth child data_values 0)) ”
  &&  “ ((Znth child data_values 0) < data_bound) ”
  &&  “ (SiftUpState M key_values data_values pos_values data_bound n child ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data child 0 n ((@replace_Znth Z) (parent) ((Znth child data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (child) (tmp_key) (((@replace_Znth Z) (parent) ((Znth child key_values 0)) (key_values)))) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth child data_values 0)) (parent) (((@replace_Znth Z) ((Znth parent data_values 0)) (child) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

(*----- Function pqdk_sift_down -----*)

Definition pqdk_sift_down_safety_wit_1 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (((current * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current * 2 ) + 1 )) ”
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (((current * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current * 2 ) + 1 )) ”
).

Definition pqdk_sift_down_safety_wit_1_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (((current * 2 ) + 1 ) <= INT_MAX) ”
.

Definition pqdk_sift_down_safety_wit_1_split_goal_2 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((INT_MIN) <= ((current * 2 ) + 1 )) ”
.

Definition pqdk_sift_down_safety_wit_2 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((current * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current * 2 )) ”
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((current * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current * 2 )) ”
).

Definition pqdk_sift_down_safety_wit_2_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((current * 2 ) <= INT_MAX) ”
.

Definition pqdk_sift_down_safety_wit_2_split_goal_2 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((INT_MIN) <= (current * 2 )) ”
.

Definition pqdk_sift_down_safety_wit_3 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pqdk_sift_down_safety_wit_4 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_sift_down_safety_wit_5 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (((current * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current * 2 ) + 1 )) ”
.

Definition pqdk_sift_down_safety_wit_6 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((current * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current * 2 )) ”
.

Definition pqdk_sift_down_safety_wit_7 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pqdk_sift_down_safety_wit_8 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_sift_down_safety_wit_9 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> ((current * 2 ) + 1 ))
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((((current * 2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((current * 2 ) + 1 ) + 1 )) ”
.

Definition pqdk_sift_down_safety_wit_10 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> ((current * 2 ) + 1 ))
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_sift_down_entail_wit_1 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z)  (PreH1 : (0 <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)),
  (store_sift_down key data pos data_bound capacity M n idx )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n idx ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (idx: Z)  (PreH1 : (0 <= idx)) (PreH2 : (idx < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)),
  (store_sift_down key data pos data_bound capacity M n idx )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n idx ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
).

Definition pqdk_sift_down_entail_wit_2 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (((current * 2 ) + 1 ) = ((current * 2 ) + 1 )) ”
  &&  “ ((((current * 2 ) + 1 ) + 1 ) = (((current * 2 ) + 1 ) + 1 )) ”
  &&  “ (((current * 2 ) + 1 ) = ((current * 2 ) + 1 )) ”
  &&  “ (0 <= ((current * 2 ) + 1 )) ”
  &&  “ (((current * 2 ) + 1 ) < n) ”
  &&  “ (0 <= (((current * 2 ) + 1 ) + 1 )) ”
  &&  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
.

Definition pqdk_sift_down_entail_wit_3_1 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right key_values 0) < (Znth left key_values 0))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < n)) (PreH12 : (0 <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < n) ”
  &&  “ (SelectedChild key_values_2 n current right ) ”
  &&  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right key_values 0) < (Znth left key_values 0))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < n)) (PreH12 : (0 <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  TT && emp 
|--
  “ (SelectedChild key_values n current (left + 1 ) ) ”
  &&  emp
).

Definition pqdk_sift_down_entail_wit_3_1_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right key_values 0) < (Znth left key_values 0))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < n)) (PreH12 : (0 <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (SelectedChild key_values n current (left + 1 ) )
.

Definition pqdk_sift_down_entail_wit_3_2 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (smallest = left)) (PreH9 : (0 <= left)) (PreH10 : (left < n)) (PreH11 : (0 <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SelectedChild key_values_2 n current smallest ) ”
  &&  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (smallest = left)) (PreH9 : (0 <= left)) (PreH10 : (left < n)) (PreH11 : (0 <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  TT && emp 
|--
  “ (SelectedChild key_values n current left ) ”
  &&  emp
).

Definition pqdk_sift_down_entail_wit_3_2_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (smallest = left)) (PreH9 : (0 <= left)) (PreH10 : (left < n)) (PreH11 : (0 <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (SelectedChild key_values n current left )
.

Definition pqdk_sift_down_entail_wit_3_3 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right key_values 0) >= (Znth left key_values 0))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < n)) (PreH12 : (0 <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SelectedChild key_values_2 n current smallest ) ”
  &&  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right key_values 0) >= (Znth left key_values 0))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < n)) (PreH12 : (0 <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  TT && emp 
|--
  “ (SelectedChild key_values n current left ) ”
  &&  emp
).

Definition pqdk_sift_down_entail_wit_3_3_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right key_values 0) >= (Znth left key_values 0))) (PreH2 : (right < n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= current)) (PreH6 : (current < n)) (PreH7 : (left = ((current * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < n)) (PreH12 : (0 <= right)) (PreH13 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (SelectedChild key_values n current left )
.

Definition pqdk_sift_down_entail_wit_4 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values_2 0) > (Znth smallest key_values_2 0)) ”
  &&  “ ((Znth current key_values 0) = (Znth current key_values_2 0)) ”
  &&  “ ((Znth current data_values 0) = (Znth current data_values_2 0)) ”
  &&  “ (0 <= (Znth current data_values_2 0)) ”
  &&  “ ((Znth current data_values_2 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values_2 0)) ”
  &&  “ ((Znth smallest data_values_2 0) < data_bound) ”
  &&  “ (SelectedChild key_values_2 n current smallest ) ”
  &&  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n current ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  TT && emp 
|--
  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ (current < smallest) ”
  &&  “ (((current * 2 ) + 1 ) < n) ”
  &&  emp
).

Definition pqdk_sift_down_entail_wit_4_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((Znth smallest data_values 0) < data_bound)
.

Definition pqdk_sift_down_entail_wit_4_split_goal_2 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (0 <= (Znth smallest data_values 0))
.

Definition pqdk_sift_down_entail_wit_4_split_goal_3 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  ((Znth current data_values 0) < data_bound)
.

Definition pqdk_sift_down_entail_wit_4_split_goal_4 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (0 <= (Znth current data_values 0))
.

Definition pqdk_sift_down_entail_wit_4_split_goal_5 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (current < smallest)
.

Definition pqdk_sift_down_entail_wit_4_split_goal_6 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (((current * 2 ) + 1 ) < n)
.

Definition pqdk_sift_down_entail_wit_5 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full data n ((@replace_Znth Z) (smallest) (tmp_data) (((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)))) )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) (tmp_key) (((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)))) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SiftDownState M key_values_2 data_values_2 pos_values_2 data_bound n smallest ) ”
  &&  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  TT && emp 
|--
  “ (SiftDownState M ((@replace_Znth Z) (smallest) (tmp_key) (((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)))) ((@replace_Znth Z) (smallest) (tmp_data) (((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)))) ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) (tmp_data) (smallest) (pos_values)))) data_bound n smallest ) ”
  &&  emp
).

Definition pqdk_sift_down_entail_wit_5_split_goal_1 :=
forall (M: partial_map) (capacity: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (SiftDownState M ((@replace_Znth Z) (smallest) (tmp_key) (((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)))) ((@replace_Znth Z) (smallest) (tmp_data) (((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)))) ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) (tmp_data) (smallest) (pos_values)))) data_bound n smallest )
.

Definition pqdk_sift_down_return_wit_1 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
).

Definition pqdk_sift_down_return_wit_1_split_goal_spatial :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z)  (PreH1 : (((current * 2 ) + 1 ) >= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
.

Definition pqdk_sift_down_return_wit_2 :=
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) <= (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
) \/
(
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) <= (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
).

Definition pqdk_sift_down_return_wit_2_split_goal_spatial :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) <= (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_heap key data pos data_bound capacity M n )
.

Definition pqdk_sift_down_partial_solve_wit_1 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (smallest = left)) (PreH9 : (0 <= left)) (PreH10 : (left < n)) (PreH11 : (0 <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (right < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (smallest = left) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (right * sizeof(INT)))) # Int  |-> (Znth right key_values 0))
  **  (IntArray.missing_i key right 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_2 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right < n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (smallest = left)) (PreH9 : (0 <= left)) (PreH10 : (left < n)) (PreH11 : (0 <= right)) (PreH12 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (right < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (smallest = left) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (left * sizeof(INT)))) # Int  |-> (Znth left key_values 0))
  **  (IntArray.missing_i key left 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_3 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= smallest)) (PreH8 : (smallest < n)) (PreH9 : (SelectedChild key_values n current smallest )) (PreH10 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (current * sizeof(INT)))) # Int  |-> (Znth current key_values 0))
  **  (IntArray.missing_i key current 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_4 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= smallest)) (PreH8 : (smallest < n)) (PreH9 : (SelectedChild key_values n current smallest )) (PreH10 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest key_values 0))
  **  (IntArray.missing_i key smallest 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_5 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (current * sizeof(INT)))) # Int  |-> (Znth current key_values 0))
  **  (IntArray.missing_i key current 0 n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_6 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= current)) (PreH5 : (current < n)) (PreH6 : (left = ((current * 2 ) + 1 ))) (PreH7 : (right = (left + 1 ))) (PreH8 : (0 <= smallest)) (PreH9 : (smallest < n)) (PreH10 : (SelectedChild key_values n current smallest )) (PreH11 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((data + (current * sizeof(INT)))) # Int  |-> (Znth current data_values 0))
  **  (IntArray.missing_i data current 0 n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_7 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((data + (current * sizeof(INT)))) # Int  |-> (Znth current data_values 0))
  **  (IntArray.missing_i data current 0 n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_sift_down_partial_solve_wit_8 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((pos + ((Znth current data_values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos (Znth current data_values 0) 0 data_bound pos_values )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_9 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest data_values 0))
  **  (IntArray.missing_i data smallest 0 n data_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)) )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_10 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full data n data_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)) )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((pos + ((Znth smallest data_values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos (Znth smallest data_values 0) 0 data_bound ((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_11 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest key_values 0))
  **  (IntArray.missing_i key smallest 0 n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_12 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (current * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key current 0 n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_13 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n ((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest data_values 0))
  **  (IntArray.missing_i data smallest 0 n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_14 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((data + (current * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data current 0 n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_15 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full data n ((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key smallest 0 n ((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)) )
  **  (IntArray.full data n ((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_sift_down_partial_solve_wit_16 :=
forall (M: partial_map) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (n: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (current: Z) (left: Z) (right: Z) (smallest: Z) (tmp_key: Z) (tmp_data: Z)  (PreH1 : (n <= capacity)) (PreH2 : (capacity <= heap_capacity)) (PreH3 : (0 <= current)) (PreH4 : (current < n)) (PreH5 : (left = ((current * 2 ) + 1 ))) (PreH6 : (right = (left + 1 ))) (PreH7 : (0 <= left)) (PreH8 : (left < n)) (PreH9 : (0 <= right)) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < n)) (PreH12 : (current < smallest)) (PreH13 : ((Znth current key_values 0) > (Znth smallest key_values 0))) (PreH14 : (tmp_key = (Znth current key_values 0))) (PreH15 : (tmp_data = (Znth current data_values 0))) (PreH16 : (0 <= (Znth current data_values 0))) (PreH17 : ((Znth current data_values 0) < data_bound)) (PreH18 : (0 <= (Znth smallest data_values 0))) (PreH19 : ((Znth smallest data_values 0) < data_bound)) (PreH20 : (SelectedChild key_values n current smallest )) (PreH21 : (SiftDownState M key_values data_values pos_values data_bound n current )),
  (IntArray.full key n ((@replace_Znth Z) (smallest) (tmp_key) (((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)))) )
  **  (IntArray.full data n ((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= current) ”
  &&  “ (current < n) ”
  &&  “ (left = ((current * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < n) ”
  &&  “ (0 <= right) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < n) ”
  &&  “ (current < smallest) ”
  &&  “ ((Znth current key_values 0) > (Znth smallest key_values 0)) ”
  &&  “ (tmp_key = (Znth current key_values 0)) ”
  &&  “ (tmp_data = (Znth current data_values 0)) ”
  &&  “ (0 <= (Znth current data_values 0)) ”
  &&  “ ((Znth current data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth smallest data_values 0)) ”
  &&  “ ((Znth smallest data_values 0) < data_bound) ”
  &&  “ (SelectedChild key_values n current smallest ) ”
  &&  “ (SiftDownState M key_values data_values pos_values data_bound n current ) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data smallest 0 n ((@replace_Znth Z) (current) ((Znth smallest data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) (tmp_key) (((@replace_Znth Z) (current) ((Znth smallest key_values 0)) (key_values)))) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth smallest data_values 0)) (current) (((@replace_Znth Z) ((Znth current data_values 0)) (smallest) (pos_values)))) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
.

(*----- Function pqdk_push -----*)

Definition pqdk_push_safety_wit_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> n)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> n)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
).

Definition pqdk_push_safety_wit_1_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> n)
|--
  “ ((n + 1 ) <= INT_MAX) ”
.

Definition pqdk_push_safety_wit_1_split_goal_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> n)
|--
  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition pqdk_push_safety_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_push_safety_wit_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> (n + 1 ))
  **  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition pqdk_push_safety_wit_4 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((size) # Int  |-> (n + 1 ))
  **  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_push_entail_wit_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
).

Definition pqdk_push_entail_wit_2 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((size) # Int  |-> (n + 1 ))
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  ((size) # Int  |-> (n + 1 ))
  **  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
|--
  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
).

Definition pqdk_push_entail_wit_2_split_goal_spatial :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (data_x) (n) (pos_values)) )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
|--
  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
.

Definition pqdk_push_return_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)),
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )
  **  ((size) # Int  |-> (n + 1 ))
|--
  ((size) # Int  |-> (n + 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )
.

Definition pqdk_push_partial_solve_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((key + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_push_partial_solve_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((size) # Int  |-> n)
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((data + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((size) # Int  |-> n)
  **  (IntArray.full data n data_values )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_push_partial_solve_wit_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((size) # Int  |-> n)
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((pos + (data_x * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos data_x 0 data_bound pos_values )
  **  (IntArray.full data (n + 1 ) ((@app Z) (data_values) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.undef_seg data (n + 1 ) capacity )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_values) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) capacity )
  **  ((size) # Int  |-> n)
.

Definition pqdk_push_partial_solve_wit_4 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)),
  ((size) # Int  |-> (n + 1 ))
  **  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
|--
  “ (0 <= n) ”
  &&  “ (n < (n + 1 )) ”
  &&  “ ((n + 1 ) <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  (store_sift_up key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) n )
  **  ((size) # Int  |-> (n + 1 ))
.

(*----- Function pqdk_decrease_key -----*)

Definition pqdk_decrease_key_entail_wit_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
).

Definition pqdk_decrease_key_entail_wit_2 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= (Znth data_x pos_values 0)) ”
  &&  “ ((Znth data_x pos_values 0) < n) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  “ (heap_index_of M_before data_values_2 pos_values_2 data_x (Znth data_x pos_values 0) ) ”
  &&  “ (heap_representation M_before key_values_2 data_values_2 pos_values_2 data_bound n ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  TT && emp 
|--
  “ (heap_index_of M_before data_values pos_values data_x (Znth data_x pos_values 0) ) ”
  &&  “ ((Znth data_x pos_values 0) < n) ”
  &&  “ (0 <= (Znth data_x pos_values 0)) ”
  &&  emp
).

Definition pqdk_decrease_key_entail_wit_2_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (heap_index_of M_before data_values pos_values data_x (Znth data_x pos_values 0) )
.

Definition pqdk_decrease_key_entail_wit_2_split_goal_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((Znth data_x pos_values 0) < n)
.

Definition pqdk_decrease_key_entail_wit_2_split_goal_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (0 <= (Znth data_x pos_values 0))
.

Definition pqdk_decrease_key_entail_wit_3 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (idx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full key n ((@replace_Znth Z) (idx) (key_x) (key_values)) )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  ((size) # Int  |-> n)
  **  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (idx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full key n ((@replace_Znth Z) (idx) (key_x) (key_values)) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx )
).

Definition pqdk_decrease_key_entail_wit_3_split_goal_spatial :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (idx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full key n ((@replace_Znth Z) (idx) (key_x) (key_values)) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx )
.

Definition pqdk_decrease_key_return_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (idx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= idx)) (PreH5 : (idx < n)),
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )
  **  ((size) # Int  |-> n)
|--
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )
.

Definition pqdk_decrease_key_partial_solve_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((pos + (data_x * sizeof(INT)))) # Int  |-> (Znth data_x pos_values 0))
  **  (IntArray.missing_i pos data_x 0 data_bound pos_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_decrease_key_partial_solve_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (idx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= idx)) (PreH5 : (idx < n)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )) (PreH7 : (heap_index_of M_before data_values pos_values data_x idx )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  “ (heap_index_of M_before data_values pos_values data_x idx ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((key + (idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key idx 0 n key_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
.

Definition pqdk_decrease_key_partial_solve_wit_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (idx: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= idx)) (PreH5 : (idx < n)),
  ((size) # Int  |-> n)
  **  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx )
|--
  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  (store_sift_up key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n idx )
  **  ((size) # Int  |-> n)
.

(*----- Function pqdk_update_or_push -----*)

Definition pqdk_update_or_push_safety_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  ((( &( "idx" ) )) # Int  |-> (Znth data_x pos_values 0))
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_update_or_push_entail_wit_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x )),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_update_or_add_pre M_before data_x key_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x )),
  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_update_or_add_pre M_before data_x key_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
).

Definition pqdk_update_or_push_entail_wit_2 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) < 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) < 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (partial_map_absent M_before data_x ) ”
  &&  (store_heap key data pos data_bound capacity M_before n )
).

Definition pqdk_update_or_push_entail_wit_2_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) < 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (partial_map_absent M_before data_x ) ”
.

Definition pqdk_update_or_push_entail_wit_2_split_goal_spatial :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) < 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  (store_heap key data pos data_bound capacity M_before n )
.

Definition pqdk_update_or_push_entail_wit_3 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  (store_heap key data pos data_bound capacity M_before n )
).

Definition pqdk_update_or_push_entail_wit_3_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
.

Definition pqdk_update_or_push_entail_wit_3_split_goal_spatial :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : ((Znth data_x pos_values 0) >= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (0 <= data_x)) (PreH6 : (data_x < data_bound)) (PreH7 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound pos_values )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  (store_heap key data pos data_bound capacity M_before n )
.

Definition pqdk_update_or_push_entail_wit_4_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  ((size) # Int  |-> (n + 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )
|--
  EX (n_after: Z) ,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x ) ”
  &&  ((size) # Int  |-> n_after)
  **  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )
|--
  “ (partial_map_update_or_add_size M_before n (n + 1 ) data_x key_x ) ”
  &&  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) (n + 1 ) )
).

Definition pqdk_update_or_push_entail_wit_4_1_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )
|--
  “ (partial_map_update_or_add_size M_before n (n + 1 ) data_x key_x ) ”
.

Definition pqdk_update_or_push_entail_wit_4_1_split_goal_spatial :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )
|--
  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) (n + 1 ) )
.

Definition pqdk_update_or_push_entail_wit_4_2 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )
|--
  EX (n_after: Z) ,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x ) ”
  &&  ((size) # Int  |-> n_after)
  **  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )
|--
  “ (partial_map_update_or_add_size M_before n n data_x key_x ) ”
  &&  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n )
).

Definition pqdk_update_or_push_entail_wit_4_2_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )
|--
  “ (partial_map_update_or_add_size M_before n n data_x key_x ) ”
.

Definition pqdk_update_or_push_entail_wit_4_2_split_goal_spatial :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )
|--
  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n )
.

Definition pqdk_update_or_push_return_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (n_after: Z)  (PreH1 : (partial_map_update_or_add_size M_before n n_after data_x key_x )),
  ((size) # Int  |-> n_after)
  **  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after )
|--
  EX (n_after_2: Z) ,
  “ (partial_map_update_or_add_size M_before n n_after_2 data_x key_x ) ”
  &&  ((size) # Int  |-> n_after_2)
  **  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after_2 )
.

Definition pqdk_update_or_push_partial_solve_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_update_or_add_pre M_before data_x key_x )) (PreH7 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_update_or_add_pre M_before data_x key_x ) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((pos + (data_x * sizeof(INT)))) # Int  |-> (Znth data_x pos_values 0))
  **  (IntArray.missing_i pos data_x 0 data_bound pos_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
.

Definition pqdk_update_or_push_partial_solve_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_absent M_before data_x )),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
|--
  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
.

Definition pqdk_update_or_push_partial_solve_wit_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_x: Z) (key_x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (0 <= data_x)) (PreH5 : (data_x < data_bound)) (PreH6 : (partial_map_decrease_key_pre M_before data_x key_x )),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
|--
  “ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
.

(*----- Function pqdk_pop -----*)

Definition pqdk_pop_safety_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((( &( "result_key" ) )) # Int  |->_)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_safety_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((( &( "result_data" ) )) # Int  |->_)
  **  (IntArray.full key n key_values )
  **  ((( &( "result_key" ) )) # Int  |-> (Znth 0 key_values 0))
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_safety_wit_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (Znth 0 key_values 0))) (PreH2 : (result_data = (Znth 0 data_values 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : (0 <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition pqdk_pop_safety_wit_4 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (Znth 0 key_values 0))) (PreH2 : (result_data = (Znth 0 data_values 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : (0 <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_5 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (Znth 0 key_values 0))) (PreH2 : (result_data = (Znth 0 data_values 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : (0 <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (result_data) ((-1)) (pos_values)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_6 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (Znth 0 key_values 0))) (PreH3 : (result_data = (Znth 0 data_values 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : (0 <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (result_data) ((-1)) (pos_values)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_safety_wit_7 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pqdk_pop_safety_wit_8 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_9 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_safety_wit_10 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_safety_wit_11 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pqdk_pop_safety_wit_12 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_13 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_safety_wit_14 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pqdk_pop_safety_wit_15 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_16 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n ((@replace_Znth Z) (0) ((Znth (n - 1 ) data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pqdk_pop_safety_wit_17 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n ((@replace_Znth Z) (0) ((Znth (n - 1 ) data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_18 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (0 < (n - 1 ))) (PreH3 : ((n - 1 ) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) 0 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pqdk_pop_safety_wit_19 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (0 < (n - 1 ))) (PreH3 : ((n - 1 ) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) 0 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pqdk_pop_safety_wit_20 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (0 < (n - 1 ))) (PreH3 : ((n - 1 ) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "data_bound" ) )) # Int  |-> data_bound)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) 0 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pqdk_pop_entail_wit_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)),
  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)),
  (store_heap key data pos data_bound capacity M_before n )
|--
  EX (key_values: (@list Z))  (data_values: (@list Z))  (pos_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
).

Definition pqdk_pop_entail_wit_2 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n key_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> (Znth 0 data_values 0))
  **  ((key_out) # Int  |-> (Znth 0 key_values 0))
|--
  EX (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ ((Znth 0 key_values 0) = (Znth 0 key_values_2 0)) ”
  &&  “ ((Znth 0 data_values 0) = (Znth 0 data_values_2 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= (Znth 0 data_values 0)) ”
  &&  “ ((Znth 0 data_values 0) < data_bound) ”
  &&  “ (heap_representation M_before key_values_2 data_values_2 pos_values_2 data_bound n ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
  **  ((data_out) # Int  |-> (Znth 0 data_values 0))
  **  ((key_out) # Int  |-> (Znth 0 key_values 0))
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  TT && emp 
|--
  “ ((Znth 0 data_values 0) < data_bound) ”
  &&  “ (0 <= (Znth 0 data_values 0)) ”
  &&  emp
).

Definition pqdk_pop_entail_wit_2_split_goal_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((Znth 0 data_values 0) < data_bound)
.

Definition pqdk_pop_entail_wit_2_split_goal_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (0 <= (Znth 0 data_values 0))
.

Definition pqdk_pop_entail_wit_3 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n <> 1)) (PreH2 : (result_key = (Znth 0 key_values 0))) (PreH3 : (result_data = (Znth 0 data_values 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : (0 <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (result_data) ((-1)) (pos_values)) )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped: (Z * Z))  (key_values_2: (@list Z))  (data_values_2: (@list Z))  (pos_values_2: (@list Z)) ,
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values_2 0)) ”
  &&  “ ((Znth (n - 1 ) data_values_2 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values_2 data_values_2 pos_values_2 data_bound n popped ) ”
  &&  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values_2 )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values_2 )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values_2 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (data_bound: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n <> 1)) (PreH2 : (result_key = (Znth 0 key_values 0))) (PreH3 : (result_data = (Znth 0 data_values 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : (0 <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  TT && emp 
|--
  EX (popped: (Z * Z)) ,
  “ (1 < n) ”
  &&  “ ((Znth 0 key_values 0) = (item_key (popped))) ”
  &&  “ ((Znth 0 data_values 0) = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values ((@replace_Znth Z) ((Znth 0 data_values 0)) ((-1)) (pos_values)) data_bound n popped ) ”
  &&  emp
).

Definition pqdk_pop_entail_wit_4 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n ((@replace_Znth Z) (0) ((Znth (n - 1 ) data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  ((size) # Int  |-> (n - 1 ))
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped_2: (Z * Z)) ,
  “ (1 < n) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ ((n - 1 ) <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (partial_map_minimum M_before popped_2 ) ”
  &&  ((size) # Int  |-> (n - 1 ))
  **  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped_2)))) (n - 1 ) 0 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n ((@replace_Znth Z) (0) ((Znth (n - 1 ) data_values 0)) (data_values)) )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
|--
  EX (popped_2: (Z * Z)) ,
  “ (1 < n) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ ((n - 1 ) <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (partial_map_minimum M_before popped_2 ) ”
  &&  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped_2)))) (n - 1 ) 0 )
).

Definition pqdk_pop_return_wit_1 :=
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (Znth 0 key_values 0))) (PreH3 : (result_data = (Znth 0 data_values 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : (0 <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (result_data) ((-1)) (pos_values)) )
  **  ((size) # Int  |-> 0)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped))) ”
  &&  “ (data_out_v = (item_data (popped))) ”
  &&  “ (partial_map_minimum M_before popped ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) )
) \/
(
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (data_bound: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (Znth 0 key_values 0))) (PreH3 : (result_data = (Znth 0 data_values 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= capacity)) (PreH6 : (capacity <= heap_capacity)) (PreH7 : (0 <= result_data)) (PreH8 : (result_data < data_bound)) (PreH9 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full pos data_bound ((@replace_Znth Z) (result_data) ((-1)) (pos_values)) )
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
|--
  EX (popped: (Z * Z)) ,
  “ (result_data = (item_data (popped))) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 = (n - 1 )) ”
  &&  “ (partial_map_minimum M_before popped ) ”
  &&  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) )
).

Definition pqdk_pop_return_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (0 < (n - 1 ))) (PreH3 : ((n - 1 ) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped )),
  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) )
  **  ((size) # Int  |-> (n - 1 ))
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped_2: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped_2))) ”
  &&  “ (data_out_v = (item_data (popped_2))) ”
  &&  “ (partial_map_minimum M_before popped_2 ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped_2)))) (n - 1 ) )
.

Definition pqdk_pop_partial_solve_wit_1 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((key + (0 * sizeof(INT)))) # Int  |-> (Znth 0 key_values 0))
  **  (IntArray.missing_i key 0 0 n key_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pqdk_pop_partial_solve_wit_2 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= capacity)) (PreH3 : (capacity <= heap_capacity)) (PreH4 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  (IntArray.full key n key_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((data + (0 * sizeof(INT)))) # Int  |-> (Znth 0 data_values 0))
  **  (IntArray.missing_i data 0 0 n data_values )
  **  (IntArray.full key n key_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pqdk_pop_partial_solve_wit_3 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (Znth 0 key_values 0))) (PreH2 : (result_data = (Znth 0 data_values 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= capacity)) (PreH5 : (capacity <= heap_capacity)) (PreH6 : (0 <= result_data)) (PreH7 : (result_data < data_bound)) (PreH8 : (heap_representation M_before key_values data_values pos_values data_bound n )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (result_key = (Znth 0 key_values 0)) ”
  &&  “ (result_data = (Znth 0 data_values 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= result_data) ”
  &&  “ (result_data < data_bound) ”
  &&  “ (heap_representation M_before key_values data_values pos_values data_bound n ) ”
  &&  (((pos + (result_data * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos result_data 0 data_bound pos_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_4 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.full data n data_values )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped ) ”
  &&  (((data + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) data_values 0))
  **  (IntArray.missing_i data (n - 1 ) 0 n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_5 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  (IntArray.full pos data_bound pos_values )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped ) ”
  &&  (((pos + ((Znth (n - 1 ) data_values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos (Znth (n - 1 ) data_values 0) 0 data_bound pos_values )
  **  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_6 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.full key n key_values )
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped ) ”
  &&  (((key + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) key_values 0))
  **  (IntArray.missing_i key (n - 1 ) 0 n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_7 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full key n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped ) ”
  &&  (((key + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key 0 0 n key_values )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_8 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  (IntArray.full data n data_values )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped ) ”
  &&  (((data + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) data_values 0))
  **  (IntArray.missing_i data (n - 1 ) 0 n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_9 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (key_values: (@list Z)) (data_values: (@list Z)) (pos_values: (@list Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (0 <= (n - 1 ))) (PreH8 : ((n - 1 ) < n)) (PreH9 : (0 <= (Znth (n - 1 ) data_values 0))) (PreH10 : ((Znth (n - 1 ) data_values 0) < data_bound)) (PreH11 : (PopMarkedState M_before key_values data_values pos_values data_bound n popped )),
  (IntArray.full data n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (1 < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (0 <= (Znth (n - 1 ) data_values 0)) ”
  &&  “ ((Znth (n - 1 ) data_values 0) < data_bound) ”
  &&  “ (PopMarkedState M_before key_values data_values pos_values data_bound n popped ) ”
  &&  (((data + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data 0 0 n data_values )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) key_values 0)) (key_values)) )
  **  (IntArray.full pos data_bound ((@replace_Znth Z) ((Znth (n - 1 ) data_values 0)) (0) (pos_values)) )
  **  ((size) # Int  |-> n)
  **  (IntArray.undef_seg key n capacity )
  **  (IntArray.undef_seg data n capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Definition pqdk_pop_partial_solve_wit_10 :=
forall (M_before: partial_map) (n: Z) (capacity: Z) (key: Z) (data: Z) (pos: Z) (size: Z) (data_bound: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (1 < n)) (PreH2 : (0 < (n - 1 ))) (PreH3 : ((n - 1 ) <= capacity)) (PreH4 : (capacity <= heap_capacity)) (PreH5 : (result_key = (item_key (popped)))) (PreH6 : (result_data = (item_data (popped)))) (PreH7 : (partial_map_minimum M_before popped )),
  ((size) # Int  |-> (n - 1 ))
  **  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) 0 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  “ (0 <= 0) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ ((n - 1 ) <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (1 < n) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ ((n - 1 ) <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (partial_map_minimum M_before popped ) ”
  &&  (store_sift_down key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) 0 )
  **  ((size) # Int  |-> (n - 1 ))
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
.

Module Type VC_Correct.


Axiom proof_of_pqdk_sift_up_safety_wit_1 : pqdk_sift_up_safety_wit_1.
Axiom proof_of_pqdk_sift_up_safety_wit_2 : pqdk_sift_up_safety_wit_2.
Axiom proof_of_pqdk_sift_up_safety_wit_3 : pqdk_sift_up_safety_wit_3.
Axiom proof_of_pqdk_sift_up_safety_wit_4 : pqdk_sift_up_safety_wit_4.
Axiom proof_of_pqdk_sift_up_safety_wit_5 : pqdk_sift_up_safety_wit_5.
Axiom proof_of_pqdk_sift_up_entail_wit_1 : pqdk_sift_up_entail_wit_1.
Axiom proof_of_pqdk_sift_up_entail_wit_2 : pqdk_sift_up_entail_wit_2.
Axiom proof_of_pqdk_sift_up_entail_wit_3 : pqdk_sift_up_entail_wit_3.
Axiom proof_of_pqdk_sift_up_entail_wit_4 : pqdk_sift_up_entail_wit_4.
Axiom proof_of_pqdk_sift_up_return_wit_1 : pqdk_sift_up_return_wit_1.
Axiom proof_of_pqdk_sift_up_return_wit_2 : pqdk_sift_up_return_wit_2.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_1 : pqdk_sift_up_partial_solve_wit_1.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_2 : pqdk_sift_up_partial_solve_wit_2.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_3 : pqdk_sift_up_partial_solve_wit_3.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_4 : pqdk_sift_up_partial_solve_wit_4.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_5 : pqdk_sift_up_partial_solve_wit_5.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_6 : pqdk_sift_up_partial_solve_wit_6.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_7 : pqdk_sift_up_partial_solve_wit_7.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_8 : pqdk_sift_up_partial_solve_wit_8.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_9 : pqdk_sift_up_partial_solve_wit_9.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_10 : pqdk_sift_up_partial_solve_wit_10.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_11 : pqdk_sift_up_partial_solve_wit_11.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_12 : pqdk_sift_up_partial_solve_wit_12.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_13 : pqdk_sift_up_partial_solve_wit_13.
Axiom proof_of_pqdk_sift_up_partial_solve_wit_14 : pqdk_sift_up_partial_solve_wit_14.
Axiom proof_of_pqdk_sift_down_safety_wit_1 : pqdk_sift_down_safety_wit_1.
Axiom proof_of_pqdk_sift_down_safety_wit_2 : pqdk_sift_down_safety_wit_2.
Axiom proof_of_pqdk_sift_down_safety_wit_3 : pqdk_sift_down_safety_wit_3.
Axiom proof_of_pqdk_sift_down_safety_wit_4 : pqdk_sift_down_safety_wit_4.
Axiom proof_of_pqdk_sift_down_safety_wit_5 : pqdk_sift_down_safety_wit_5.
Axiom proof_of_pqdk_sift_down_safety_wit_6 : pqdk_sift_down_safety_wit_6.
Axiom proof_of_pqdk_sift_down_safety_wit_7 : pqdk_sift_down_safety_wit_7.
Axiom proof_of_pqdk_sift_down_safety_wit_8 : pqdk_sift_down_safety_wit_8.
Axiom proof_of_pqdk_sift_down_safety_wit_9 : pqdk_sift_down_safety_wit_9.
Axiom proof_of_pqdk_sift_down_safety_wit_10 : pqdk_sift_down_safety_wit_10.
Axiom proof_of_pqdk_sift_down_entail_wit_1 : pqdk_sift_down_entail_wit_1.
Axiom proof_of_pqdk_sift_down_entail_wit_2 : pqdk_sift_down_entail_wit_2.
Axiom proof_of_pqdk_sift_down_entail_wit_3_1 : pqdk_sift_down_entail_wit_3_1.
Axiom proof_of_pqdk_sift_down_entail_wit_3_2 : pqdk_sift_down_entail_wit_3_2.
Axiom proof_of_pqdk_sift_down_entail_wit_3_3 : pqdk_sift_down_entail_wit_3_3.
Axiom proof_of_pqdk_sift_down_entail_wit_4 : pqdk_sift_down_entail_wit_4.
Axiom proof_of_pqdk_sift_down_entail_wit_5 : pqdk_sift_down_entail_wit_5.
Axiom proof_of_pqdk_sift_down_return_wit_1 : pqdk_sift_down_return_wit_1.
Axiom proof_of_pqdk_sift_down_return_wit_2 : pqdk_sift_down_return_wit_2.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_1 : pqdk_sift_down_partial_solve_wit_1.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_2 : pqdk_sift_down_partial_solve_wit_2.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_3 : pqdk_sift_down_partial_solve_wit_3.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_4 : pqdk_sift_down_partial_solve_wit_4.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_5 : pqdk_sift_down_partial_solve_wit_5.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_6 : pqdk_sift_down_partial_solve_wit_6.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_7 : pqdk_sift_down_partial_solve_wit_7.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_8 : pqdk_sift_down_partial_solve_wit_8.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_9 : pqdk_sift_down_partial_solve_wit_9.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_10 : pqdk_sift_down_partial_solve_wit_10.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_11 : pqdk_sift_down_partial_solve_wit_11.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_12 : pqdk_sift_down_partial_solve_wit_12.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_13 : pqdk_sift_down_partial_solve_wit_13.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_14 : pqdk_sift_down_partial_solve_wit_14.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_15 : pqdk_sift_down_partial_solve_wit_15.
Axiom proof_of_pqdk_sift_down_partial_solve_wit_16 : pqdk_sift_down_partial_solve_wit_16.
Axiom proof_of_pqdk_push_safety_wit_1 : pqdk_push_safety_wit_1.
Axiom proof_of_pqdk_push_safety_wit_2 : pqdk_push_safety_wit_2.
Axiom proof_of_pqdk_push_safety_wit_3 : pqdk_push_safety_wit_3.
Axiom proof_of_pqdk_push_safety_wit_4 : pqdk_push_safety_wit_4.
Axiom proof_of_pqdk_push_entail_wit_1 : pqdk_push_entail_wit_1.
Axiom proof_of_pqdk_push_entail_wit_2 : pqdk_push_entail_wit_2.
Axiom proof_of_pqdk_push_return_wit_1 : pqdk_push_return_wit_1.
Axiom proof_of_pqdk_push_partial_solve_wit_1 : pqdk_push_partial_solve_wit_1.
Axiom proof_of_pqdk_push_partial_solve_wit_2 : pqdk_push_partial_solve_wit_2.
Axiom proof_of_pqdk_push_partial_solve_wit_3 : pqdk_push_partial_solve_wit_3.
Axiom proof_of_pqdk_push_partial_solve_wit_4 : pqdk_push_partial_solve_wit_4.
Axiom proof_of_pqdk_decrease_key_entail_wit_1 : pqdk_decrease_key_entail_wit_1.
Axiom proof_of_pqdk_decrease_key_entail_wit_2 : pqdk_decrease_key_entail_wit_2.
Axiom proof_of_pqdk_decrease_key_entail_wit_3 : pqdk_decrease_key_entail_wit_3.
Axiom proof_of_pqdk_decrease_key_return_wit_1 : pqdk_decrease_key_return_wit_1.
Axiom proof_of_pqdk_decrease_key_partial_solve_wit_1 : pqdk_decrease_key_partial_solve_wit_1.
Axiom proof_of_pqdk_decrease_key_partial_solve_wit_2 : pqdk_decrease_key_partial_solve_wit_2.
Axiom proof_of_pqdk_decrease_key_partial_solve_wit_3 : pqdk_decrease_key_partial_solve_wit_3.
Axiom proof_of_pqdk_update_or_push_safety_wit_1 : pqdk_update_or_push_safety_wit_1.
Axiom proof_of_pqdk_update_or_push_entail_wit_1 : pqdk_update_or_push_entail_wit_1.
Axiom proof_of_pqdk_update_or_push_entail_wit_2 : pqdk_update_or_push_entail_wit_2.
Axiom proof_of_pqdk_update_or_push_entail_wit_3 : pqdk_update_or_push_entail_wit_3.
Axiom proof_of_pqdk_update_or_push_entail_wit_4_1 : pqdk_update_or_push_entail_wit_4_1.
Axiom proof_of_pqdk_update_or_push_entail_wit_4_2 : pqdk_update_or_push_entail_wit_4_2.
Axiom proof_of_pqdk_update_or_push_return_wit_1 : pqdk_update_or_push_return_wit_1.
Axiom proof_of_pqdk_update_or_push_partial_solve_wit_1 : pqdk_update_or_push_partial_solve_wit_1.
Axiom proof_of_pqdk_update_or_push_partial_solve_wit_2 : pqdk_update_or_push_partial_solve_wit_2.
Axiom proof_of_pqdk_update_or_push_partial_solve_wit_3 : pqdk_update_or_push_partial_solve_wit_3.
Axiom proof_of_pqdk_pop_safety_wit_1 : pqdk_pop_safety_wit_1.
Axiom proof_of_pqdk_pop_safety_wit_2 : pqdk_pop_safety_wit_2.
Axiom proof_of_pqdk_pop_safety_wit_3 : pqdk_pop_safety_wit_3.
Axiom proof_of_pqdk_pop_safety_wit_4 : pqdk_pop_safety_wit_4.
Axiom proof_of_pqdk_pop_safety_wit_5 : pqdk_pop_safety_wit_5.
Axiom proof_of_pqdk_pop_safety_wit_6 : pqdk_pop_safety_wit_6.
Axiom proof_of_pqdk_pop_safety_wit_7 : pqdk_pop_safety_wit_7.
Axiom proof_of_pqdk_pop_safety_wit_8 : pqdk_pop_safety_wit_8.
Axiom proof_of_pqdk_pop_safety_wit_9 : pqdk_pop_safety_wit_9.
Axiom proof_of_pqdk_pop_safety_wit_10 : pqdk_pop_safety_wit_10.
Axiom proof_of_pqdk_pop_safety_wit_11 : pqdk_pop_safety_wit_11.
Axiom proof_of_pqdk_pop_safety_wit_12 : pqdk_pop_safety_wit_12.
Axiom proof_of_pqdk_pop_safety_wit_13 : pqdk_pop_safety_wit_13.
Axiom proof_of_pqdk_pop_safety_wit_14 : pqdk_pop_safety_wit_14.
Axiom proof_of_pqdk_pop_safety_wit_15 : pqdk_pop_safety_wit_15.
Axiom proof_of_pqdk_pop_safety_wit_16 : pqdk_pop_safety_wit_16.
Axiom proof_of_pqdk_pop_safety_wit_17 : pqdk_pop_safety_wit_17.
Axiom proof_of_pqdk_pop_safety_wit_18 : pqdk_pop_safety_wit_18.
Axiom proof_of_pqdk_pop_safety_wit_19 : pqdk_pop_safety_wit_19.
Axiom proof_of_pqdk_pop_safety_wit_20 : pqdk_pop_safety_wit_20.
Axiom proof_of_pqdk_pop_entail_wit_1 : pqdk_pop_entail_wit_1.
Axiom proof_of_pqdk_pop_entail_wit_2 : pqdk_pop_entail_wit_2.
Axiom proof_of_pqdk_pop_entail_wit_3 : pqdk_pop_entail_wit_3.
Axiom proof_of_pqdk_pop_entail_wit_4 : pqdk_pop_entail_wit_4.
Axiom proof_of_pqdk_pop_return_wit_1 : pqdk_pop_return_wit_1.
Axiom proof_of_pqdk_pop_return_wit_2 : pqdk_pop_return_wit_2.
Axiom proof_of_pqdk_pop_partial_solve_wit_1 : pqdk_pop_partial_solve_wit_1.
Axiom proof_of_pqdk_pop_partial_solve_wit_2 : pqdk_pop_partial_solve_wit_2.
Axiom proof_of_pqdk_pop_partial_solve_wit_3 : pqdk_pop_partial_solve_wit_3.
Axiom proof_of_pqdk_pop_partial_solve_wit_4 : pqdk_pop_partial_solve_wit_4.
Axiom proof_of_pqdk_pop_partial_solve_wit_5 : pqdk_pop_partial_solve_wit_5.
Axiom proof_of_pqdk_pop_partial_solve_wit_6 : pqdk_pop_partial_solve_wit_6.
Axiom proof_of_pqdk_pop_partial_solve_wit_7 : pqdk_pop_partial_solve_wit_7.
Axiom proof_of_pqdk_pop_partial_solve_wit_8 : pqdk_pop_partial_solve_wit_8.
Axiom proof_of_pqdk_pop_partial_solve_wit_9 : pqdk_pop_partial_solve_wit_9.
Axiom proof_of_pqdk_pop_partial_solve_wit_10 : pqdk_pop_partial_solve_wit_10.

End VC_Correct.
