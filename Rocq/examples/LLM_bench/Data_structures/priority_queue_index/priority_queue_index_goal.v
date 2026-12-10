From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.
Local Open Scope sac.

Module Specs.
Module pop.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (S_before: (@multiset (Z * Z))),
HoareFun ([ * i32;  * i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as n), ((_ as data_out), (_ as key_out))))) =>
  (“ (1 <= n) ”
  &&  (store_heap key data S_before n )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)))
  (fun '((_ as key), ((_ as data), ((_ as n), ((_ as data_out), (_ as key_out))))) (_ : unit) =>
  (EX (popped: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped))) ”
  &&  “ (data_out_v = (item_data (popped))) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped)) (n - 1 ) )))
  F.
End pop.
Module build.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (key_input: (@list Z)),
ALL (data_input: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )))
  (fun '((_ as key), ((_ as data), (_ as n))) (_ : unit) =>
  ((store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )))
  F.
End build.
Module push.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (S_before: (@multiset (Z * Z))),
HoareFun ([ * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as n), ((_ as data_x), (_ as key_x))))) =>
  (“ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  (store_heap key data S_before n )))
  (fun '((_ as key), ((_ as data), ((_ as n), ((_ as data_x), (_ as key_x))))) (_ : unit) =>
  ((store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )))
  F.
End push.
End Specs.

Module FnPtrSpec.
Module pop.
Definition default : Assertion :=
  func_ptr_spec ( &( "pop" ) ) Specs.pop.default.
End pop.
Module build.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End build.
Module push.
Definition default : Assertion :=
  func_ptr_spec ( &( "push" ) ) Specs.push.default.
End push.
End FnPtrSpec.

(*----- Function push -----*)

Definition push_safety_wit_1 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 <= child)) (PreH4 : (child <= n)) (PreH5 : (PushSource key_written data_written S_before n data_x key_x )) (PreH6 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition push_safety_wit_2 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (((child - 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition push_safety_wit_3 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((child - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (child - 1 )) ”
.

Definition push_safety_wit_4 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition push_safety_wit_5 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition push_entail_wit_1 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)),
  (store_heap key data S_before n )
|--
  EX (key_base: (@list Z))  (data_base: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (heap_representation S_before key_base data_base n ) ”
  &&  (IntArray.full key n key_base )
  **  (IntArray.undef_seg key n (n + 1 ) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data n data_base )
  **  (IntArray.undef_seg data n (n + 1 ) )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)),
  (store_heap key data S_before n )
|--
  EX (key_base: (@list Z))  (data_base: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (heap_representation S_before key_base data_base n ) ”
  &&  (IntArray.full key n key_base )
  **  (IntArray.undef_seg key n (n + 1 ) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data n data_base )
  **  (IntArray.undef_seg data n (n + 1 ) )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
).

Definition push_entail_wit_2 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_base: (@list Z)) (data_base: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n )),
  (IntArray.full data (n + 1 ) ((@app Z) (data_base) (((@cons Z) (data_x) ((@nil Z))))) )
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_base) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  EX (key_written: (@list Z))  (data_written: (@list Z))  (key_current: (@list Z))  (data_current: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n n data_x key_x ) ”
  &&  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (data_x: Z) (key_x: Z) (key_base: (@list Z)) (data_base: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n )),
  TT && emp 
|--
  EX (key_written: (@list Z))  (data_written: (@list Z)) ,
  “ (n <= n) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written ((@app Z) (key_base) (((@cons Z) (key_x) ((@nil Z))))) ((@app Z) (data_base) (((@cons Z) (data_x) ((@nil Z))))) n n data_x key_x ) ”
  &&  emp
).

Definition push_entail_wit_3 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  EX (key_written_2: (@list Z))  (data_written_2: (@list Z))  (key_current_2: (@list Z))  (data_current_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) <= n) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 n child data_x key_x ) ”
  &&  (IntArray.full key (n + 1 ) key_current_2 )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current_2 )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  TT && emp 
|--
  EX (key_written_2: (@list Z))  (data_written_2: (@list Z)) ,
  “ (0 < child) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) <= n) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 key_current data_current n child data_x key_x ) ”
  &&  emp
).

Definition push_entail_wit_4 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  EX (key_written_2: (@list Z))  (data_written_2: (@list Z))  (key_current_2: (@list Z))  (data_current_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_current_2 0) <= (Znth child key_current_2 0)) ”
  &&  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x ) ”
  &&  “ (PushResult S_before key_current_2 data_current_2 n data_x key_x ) ”
  &&  (IntArray.full key (n + 1 ) key_current_2 )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current_2 )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  TT && emp 
|--
  “ (PushResult S_before key_current data_current n data_x key_x ) ”
  &&  emp
).

Definition push_entail_wit_4_split_goal_1 :=
forall (S_before: (@multiset (Z * Z))) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (PushResult S_before key_current data_current n data_x key_x )
.

Definition push_entail_wit_5 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full data (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent data_current 0)) (((@replace_Znth Z) (parent) ((Znth child data_current 0)) (data_current)))) )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  EX (key_written_2: (@list Z))  (data_written_2: (@list Z))  (key_current_2: (@list Z))  (data_current_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent <= n) ”
  &&  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 n parent data_x key_x ) ”
  &&  (IntArray.full key (n + 1 ) key_current_2 )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current_2 )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  TT && emp 
|--
  EX (key_written_2: (@list Z))  (data_written_2: (@list Z)) ,
  “ (PushSource key_written_2 data_written_2 S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 ((@replace_Znth Z) (child) ((Znth (heap_parent (child)) key_current 0)) (((@replace_Znth Z) ((heap_parent (child))) ((Znth child key_current 0)) (key_current)))) ((@replace_Znth Z) (child) ((Znth (heap_parent (child)) data_current 0)) (((@replace_Znth Z) ((heap_parent (child))) ((Znth child data_current 0)) (data_current)))) n (heap_parent (child)) data_x key_x ) ”
  &&  emp
).

Definition push_return_wit_1 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  (store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  (store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )
).

Definition push_return_wit_1_split_goal_spatial :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource key_written data_written S_before n data_x key_x )) (PreH7 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  (store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )
.

Definition push_return_wit_2 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushResult S_before key_current data_current n data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  (store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushResult S_before key_current data_current n data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  (store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )
).

Definition push_return_wit_2_split_goal_spatial :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushResult S_before key_current data_current n data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  (store_heap key data ((@multiset_insert (Z * Z)) (S_before) ((heap_item (key_x) (data_x)))) (n + 1 ) )
.

Definition push_partial_solve_wit_1 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (key_base: (@list Z)) (data_base: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n )),
  (IntArray.full key n key_base )
  **  (IntArray.undef_seg key n (n + 1 ) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data n data_base )
  **  (IntArray.undef_seg data n (n + 1 ) )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (heap_representation S_before key_base data_base n ) ”
  &&  (((key + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.full key n key_base )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data n data_base )
  **  (IntArray.undef_seg data n (n + 1 ) )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_2 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (key_x: Z) (key_base: (@list Z)) (data_base: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (heap_representation S_before key_base data_base n )),
  (IntArray.full key (n + 1 ) ((@app Z) (key_base) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data n data_base )
  **  (IntArray.undef_seg data n (n + 1 ) )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (heap_representation S_before key_base data_base n ) ”
  &&  (((data + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.full key (n + 1 ) ((@app Z) (key_base) (((@cons Z) (key_x) ((@nil Z))))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data n data_base )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_3 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource key_written data_written S_before n data_x key_x )) (PreH10 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |-> (Znth parent key_current 0))
  **  (IntArray.missing_i key parent 0 (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_4 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource key_written data_written S_before n data_x key_x )) (PreH10 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child key_current 0))
  **  (IntArray.missing_i key child 0 (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_5 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |-> (Znth parent key_current 0))
  **  (IntArray.missing_i key parent 0 (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_6 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child key_current 0))
  **  (IntArray.missing_i key child 0 (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_7 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key parent 0 (n + 1 ) key_current )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_8 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key child 0 (n + 1 ) ((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_9 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |-> (Znth parent data_current 0))
  **  (IntArray.missing_i data parent 0 (n + 1 ) data_current )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_10 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |-> (Znth child data_current 0))
  **  (IntArray.missing_i data child 0 (n + 1 ) data_current )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_11 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full data (n + 1 ) data_current )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data parent 0 (n + 1 ) data_current )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

Definition push_partial_solve_wit_12 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_x: Z) (key_x: Z) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource key_written data_written S_before n data_x key_x )) (PreH11 : (PushLoopState key_written data_written key_current data_current n child data_x key_x )),
  (IntArray.full data (n + 1 ) ((@replace_Znth Z) (parent) ((Znth child data_current 0)) (data_current)) )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource key_written data_written S_before n data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current n child data_x key_x ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data child 0 (n + 1 ) ((@replace_Znth Z) (parent) ((Znth child data_current 0)) (data_current)) )
  **  (IntArray.full key (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.undef_seg key (n + 1 ) heap_capacity )
  **  (IntArray.undef_seg data (n + 1 ) heap_capacity )
.

(*----- Function build -----*)

Definition build_safety_wit_1 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (key_input)) = n)) (PreH4 : (((@Zlength Z) (data_input)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_2 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (key_input)) = n)) (PreH5 : (((@Zlength Z) (data_input)) = n)),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ False ”
.

Definition build_safety_wit_3 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= child)) (PreH8 : (child <= i)) (PreH9 : (((@Zlength Z) (key_input)) = n)) (PreH10 : (((@Zlength Z) (data_input)) = n)) (PreH11 : (BuildPrefixState S_prefix key_input data_input i )) (PreH12 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH13 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_safety_wit_4 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (((child - 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition build_safety_wit_5 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((child - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (child - 1 )) ”
.

Definition build_safety_wit_6 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_7 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "data_x" ) )) # Int  |-> data_x)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "key_x" ) )) # Int  |-> key_x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition build_safety_wit_8 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_9 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_10 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 < child)) (PreH8 : (child <= i)) (PreH9 : (0 <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_11 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 < child)) (PreH8 : (child <= i)) (PreH9 : (0 <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_entail_wit_1 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (key_input)) = n)) (PreH4 : (((@Zlength Z) (data_input)) = n)),
  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (“ (n = 0) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity ))
  ||
  (EX (S_prefix: (@multiset (Z * Z)))  (key_prefix: (@list Z))  (data_prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input 1 ) ”
  &&  “ (heap_representation S_prefix key_prefix data_prefix 1 ) ”
  &&  (IntArray.full key 1 key_prefix )
  **  (IntArray.seg key 1 n ((@sublist Z) (1) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data 1 data_prefix )
  **  (IntArray.seg data 1 n ((@sublist Z) (1) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity ))
.

Definition build_entail_wit_2 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.full key i key_prefix )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written: (@list Z))  (data_written: (@list Z))  (key_current: (@list Z))  (data_current: (@list Z)) ,
  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0) = (Znth i data_input 0)) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0) = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix_2 i (Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0) (Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0) ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i i (Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0) (Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0) ) ”
  &&  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.full key i key_prefix )
  **  (IntArray.full data i data_prefix )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written: (@list Z))  (data_written: (@list Z))  (key_current: (@list Z))  (data_current: (@list Z)) ,
  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0) = (Znth i data_input 0)) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0) = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix_2 i (Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0) (Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0) ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i i (Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0) (Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0) ) ”
  &&  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
).

Definition build_entail_wit_3 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written_2: (@list Z))  (data_written_2: (@list Z))  (key_current_2: (@list Z))  (data_current_2: (@list Z)) ,
  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) <= i) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written_2 data_written_2 S_prefix_2 i data_x key_x ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 i child data_x key_x ) ”
  &&  (IntArray.full key (i + 1 ) key_current_2 )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current_2 )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  TT && emp 
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written_2: (@list Z))  (data_written_2: (@list Z)) ,
  “ (0 < child) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) <= i) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written_2 data_written_2 S_prefix_2 i (Znth i data_input 0) (Znth i key_input 0) ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 key_current data_current i child (Znth i data_input 0) (Znth i key_input 0) ) ”
  &&  emp
).

Definition build_entail_wit_4 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written_2: (@list Z))  (data_written_2: (@list Z))  (key_current_2: (@list Z))  (data_current_2: (@list Z)) ,
  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ ((Znth parent key_current_2 0) <= (Znth child key_current_2 0)) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written_2 data_written_2 S_prefix_2 i data_x key_x ) ”
  &&  “ (PushResult S_prefix_2 key_current_2 data_current_2 i data_x key_x ) ”
  &&  (IntArray.full key (i + 1 ) key_current_2 )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current_2 )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  TT && emp 
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written_2: (@list Z))  (data_written_2: (@list Z)) ,
  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written_2 data_written_2 S_prefix_2 i (Znth i data_input 0) (Znth i key_input 0) ) ”
  &&  “ (PushResult S_prefix_2 key_current data_current i (Znth i data_input 0) (Znth i key_input 0) ) ”
  &&  emp
).

Definition build_entail_wit_5 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full data (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent data_current 0)) (((@replace_Znth Z) (parent) ((Znth child data_current 0)) (data_current)))) )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written_2: (@list Z))  (data_written_2: (@list Z))  (key_current_2: (@list Z))  (data_current_2: (@list Z)) ,
  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent <= i) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written_2 data_written_2 S_prefix_2 i data_x key_x ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 key_current_2 data_current_2 i parent data_x key_x ) ”
  &&  (IntArray.full key (i + 1 ) key_current_2 )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current_2 )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  TT && emp 
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_written_2: (@list Z))  (data_written_2: (@list Z)) ,
  “ (BuildPrefixState S_prefix_2 key_input data_input i ) ”
  &&  “ (PushSource key_written_2 data_written_2 S_prefix_2 i (Znth i data_input 0) (Znth i key_input 0) ) ”
  &&  “ (PushLoopState key_written_2 data_written_2 ((@replace_Znth Z) (child) ((Znth (heap_parent (child)) key_current 0)) (((@replace_Znth Z) ((heap_parent (child))) ((Znth child key_current 0)) (key_current)))) ((@replace_Znth Z) (child) ((Znth (heap_parent (child)) data_current 0)) (((@replace_Znth Z) ((heap_parent (child))) ((Znth child data_current 0)) (data_current)))) i (heap_parent (child)) (Znth i data_input 0) (Znth i key_input 0) ) ”
  &&  emp
).

Definition build_entail_wit_6_1 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_prefix: (@list Z))  (data_prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1 ) ) ”
  &&  “ (heap_representation S_prefix_2 key_prefix data_prefix (i + 1 ) ) ”
  &&  (IntArray.full key (i + 1 ) key_prefix )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_prefix )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= child)) (PreH9 : (child <= i)) (PreH10 : (((@Zlength Z) (key_input)) = n)) (PreH11 : (((@Zlength Z) (data_input)) = n)) (PreH12 : (BuildPrefixState S_prefix key_input data_input i )) (PreH13 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH14 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  TT && emp 
|--
  EX (S_prefix_2: (@multiset (Z * Z))) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (key_input))) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1 ) ) ”
  &&  “ (heap_representation S_prefix_2 key_current data_current (i + 1 ) ) ”
  &&  emp
).

Definition build_entail_wit_6_2 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 < child)) (PreH8 : (child <= i)) (PreH9 : (0 <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (S_prefix_2: (@multiset (Z * Z)))  (key_prefix: (@list Z))  (data_prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1 ) ) ”
  &&  “ (heap_representation S_prefix_2 key_prefix data_prefix (i + 1 ) ) ”
  &&  (IntArray.full key (i + 1 ) key_prefix )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_prefix )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 < child)) (PreH8 : (child <= i)) (PreH9 : (0 <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : ((Znth parent key_current 0) <= (Znth child key_current 0))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushResult S_prefix key_current data_current i data_x key_x )),
  TT && emp 
|--
  EX (S_prefix_2: (@multiset (Z * Z))) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (key_input))) ”
  &&  “ (BuildPrefixState S_prefix_2 key_input data_input (i + 1 ) ) ”
  &&  “ (heap_representation S_prefix_2 key_current data_current (i + 1 ) ) ”
  &&  emp
).

Definition build_return_wit_1 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (key_input)) = n)) (PreH5 : (((@Zlength Z) (data_input)) = n)),
  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (key_input)) = n)) (PreH5 : (((@Zlength Z) (data_input)) = n)),
  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )
).

Definition build_return_wit_1_split_goal_spatial :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (key_input)) = n)) (PreH5 : (((@Zlength Z) (data_input)) = n)),
  (IntArray.full key n key_input )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n data_input )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )
.

Definition build_return_wit_2 :=
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.full key i key_prefix )
  **  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )
) \/
(
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.full key i key_prefix )
  **  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )
).

Definition build_return_wit_2_split_goal_spatial :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.full key i key_prefix )
  **  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  (store_heap key data ((@list_to_multiset (Z * Z)) ((pair_list (key_input) (data_input)))) n )
.

Definition build_partial_solve_wit_1 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.full key i key_prefix )
  **  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (heap_representation S_prefix key_prefix data_prefix i ) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (data_input)) 0))
  **  (IntArray.missing_i data i i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.full key i key_prefix )
  **  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_2 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_prefix: (@list Z)) (data_prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (key_input)) = n)) (PreH7 : (((@Zlength Z) (data_input)) = n)) (PreH8 : (BuildPrefixState S_prefix key_input data_input i )) (PreH9 : (heap_representation S_prefix key_prefix data_prefix i )),
  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.full key i key_prefix )
  **  (IntArray.seg key i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (heap_representation S_prefix key_prefix data_prefix i ) ”
  &&  (((key + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (key_input)) 0))
  **  (IntArray.missing_i key i i n ((@sublist Z) (i) (n) (key_input)) )
  **  (IntArray.seg data i n ((@sublist Z) (i) (n) (data_input)) )
  **  (IntArray.full key i key_prefix )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data i data_prefix )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_3 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 < child)) (PreH8 : (child <= i)) (PreH9 : (0 <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : (((@Zlength Z) (key_input)) = n)) (PreH14 : (((@Zlength Z) (data_input)) = n)) (PreH15 : (BuildPrefixState S_prefix key_input data_input i )) (PreH16 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH17 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |-> (Znth parent key_current 0))
  **  (IntArray.missing_i key parent 0 (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_4 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : (data_x = (Znth i data_input 0))) (PreH2 : (key_x = (Znth i key_input 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 < child)) (PreH8 : (child <= i)) (PreH9 : (0 <= parent)) (PreH10 : (parent < child)) (PreH11 : (parent <= i)) (PreH12 : (parent = (heap_parent (child)))) (PreH13 : (((@Zlength Z) (key_input)) = n)) (PreH14 : (((@Zlength Z) (data_input)) = n)) (PreH15 : (BuildPrefixState S_prefix key_input data_input i )) (PreH16 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH17 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child key_current 0))
  **  (IntArray.missing_i key child 0 (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_5 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |-> (Znth parent key_current 0))
  **  (IntArray.missing_i key parent 0 (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_6 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child key_current 0))
  **  (IntArray.missing_i key child 0 (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_7 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((key + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key parent 0 (i + 1 ) key_current )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_8 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key child 0 (i + 1 ) ((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_9 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |-> (Znth parent data_current 0))
  **  (IntArray.missing_i data parent 0 (i + 1 ) data_current )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_10 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |-> (Znth child data_current 0))
  **  (IntArray.missing_i data child 0 (i + 1 ) data_current )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_11 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full data (i + 1 ) data_current )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((data + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data parent 0 (i + 1 ) data_current )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

Definition build_partial_solve_wit_12 :=
forall (key_input: (@list Z)) (data_input: (@list Z)) (key: Z) (data: Z) (n: Z) (S_prefix: (@multiset (Z * Z))) (key_written: (@list Z)) (data_written: (@list Z)) (key_current: (@list Z)) (data_current: (@list Z)) (data_x: Z) (i: Z) (key_x: Z) (child: Z) (parent: Z)  (PreH1 : ((Znth parent key_current 0) > (Znth child key_current 0))) (PreH2 : (data_x = (Znth i data_input 0))) (PreH3 : (key_x = (Znth i key_input 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (1 <= i)) (PreH7 : (i < n)) (PreH8 : (0 < child)) (PreH9 : (child <= i)) (PreH10 : (0 <= parent)) (PreH11 : (parent < child)) (PreH12 : (parent <= i)) (PreH13 : (parent = (heap_parent (child)))) (PreH14 : (((@Zlength Z) (key_input)) = n)) (PreH15 : (((@Zlength Z) (data_input)) = n)) (PreH16 : (BuildPrefixState S_prefix key_input data_input i )) (PreH17 : (PushSource key_written data_written S_prefix i data_x key_x )) (PreH18 : (PushLoopState key_written data_written key_current data_current i child data_x key_x )),
  (IntArray.full data (i + 1 ) ((@replace_Znth Z) (parent) ((Znth child data_current 0)) (data_current)) )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  “ ((Znth parent key_current 0) > (Znth child key_current 0)) ”
  &&  “ (data_x = (Znth i data_input 0)) ”
  &&  “ (key_x = (Znth i key_input 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 < child) ”
  &&  “ (child <= i) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= i) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (((@Zlength Z) (key_input)) = n) ”
  &&  “ (((@Zlength Z) (data_input)) = n) ”
  &&  “ (BuildPrefixState S_prefix key_input data_input i ) ”
  &&  “ (PushSource key_written data_written S_prefix i data_x key_x ) ”
  &&  “ (PushLoopState key_written data_written key_current data_current i child data_x key_x ) ”
  &&  (((data + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data child 0 (i + 1 ) ((@replace_Znth Z) (parent) ((Znth child data_current 0)) (data_current)) )
  **  (IntArray.full key (i + 1 ) ((@replace_Znth Z) (child) ((Znth parent key_current 0)) (((@replace_Znth Z) (parent) ((Znth child key_current 0)) (key_current)))) )
  **  (IntArray.seg key (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (key_input)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.seg data (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (data_input)) )
  **  (IntArray.undef_seg data n heap_capacity )
.

(*----- Function pop -----*)

Definition pop_safety_wit_1 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n )) (PreH4 : (PrefixMinimum before_key before_data n popped )) (PreH5 : (multiset_minimum S_before popped )),
  ((( &( "result_key" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_2 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n )) (PreH4 : (PrefixMinimum before_key before_data n popped )) (PreH5 : (multiset_minimum S_before popped )),
  ((( &( "result_data" ) )) # Int  |->_)
  **  (IntArray.full key n before_key )
  **  ((( &( "result_key" ) )) # Int  |-> (Znth 0 before_key 0))
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_3 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (heap_representation S_before before_key before_data n )) (PreH6 : (PrefixMinimum before_key before_data n popped )) (PreH7 : (multiset_minimum S_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_4 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_5 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_6 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_7 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_8 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_9 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_10 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  ((( &( "idx" ) )) # Int  |->_)
  **  (IntArray.full data n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_data 0)) (before_data)) )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_11 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (0 <= ((idx * 2 ) + 1 ))) (PreH8 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n )) (PreH10 : (PrefixMinimum before_key before_data n popped )) (PreH11 : (multiset_minimum S_before popped )) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_12 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (0 <= ((idx * 2 ) + 1 ))) (PreH8 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n )) (PreH10 : (PrefixMinimum before_key before_data n popped )) (PreH11 : (multiset_minimum S_before popped )) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (((idx * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((idx * 2 ) + 1 )) ”
.

Definition pop_safety_wit_13 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (0 <= ((idx * 2 ) + 1 ))) (PreH8 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n )) (PreH10 : (PrefixMinimum before_key before_data n popped )) (PreH11 : (multiset_minimum S_before popped )) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((idx * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx * 2 )) ”
.

Definition pop_safety_wit_14 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (0 <= ((idx * 2 ) + 1 ))) (PreH8 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n )) (PreH10 : (PrefixMinimum before_key before_data n popped )) (PreH11 : (multiset_minimum S_before popped )) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pop_safety_wit_15 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (0 <= ((idx * 2 ) + 1 ))) (PreH8 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n )) (PreH10 : (PrefixMinimum before_key before_data n popped )) (PreH11 : (multiset_minimum S_before popped )) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_16 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (0 <= ((idx * 2 ) + 1 ))) (PreH8 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH9 : (heap_representation S_before before_key before_data n )) (PreH10 : (PrefixMinimum before_key before_data n popped )) (PreH11 : (multiset_minimum S_before popped )) (PreH12 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_17 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (((idx * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((idx * 2 ) + 1 )) ”
.

Definition pop_safety_wit_18 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((idx * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx * 2 )) ”
.

Definition pop_safety_wit_19 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pop_safety_wit_20 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_21 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((((idx * 2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((idx * 2 ) + 1 ) + 1 )) ”
.

Definition pop_safety_wit_22 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_23 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (left = ((idx * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < (n - 1 ))) (PreH12 : (0 <= right)) (PreH13 : (right <= (n - 1 ))) (PreH14 : (heap_representation S_before before_key before_data n )) (PreH15 : (PrefixMinimum before_key before_data n popped )) (PreH16 : (multiset_minimum S_before popped )) (PreH17 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "smallest" ) )) # Int  |-> smallest)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_24 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (left = ((idx * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (smallest = left)) (PreH10 : (0 <= left)) (PreH11 : (left < (n - 1 ))) (PreH12 : (0 <= right)) (PreH13 : (right <= (n - 1 ))) (PreH14 : (heap_representation S_before before_key before_data n )) (PreH15 : (PrefixMinimum before_key before_data n popped )) (PreH16 : (multiset_minimum S_before popped )) (PreH17 : (PopLoopState before_key before_data current_key current_data n idx )),
  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "data_out" ) )) # Ptr  |-> data_out)
  **  ((( &( "key_out" ) )) # Ptr  |-> key_out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "result_key" ) )) # Int  |-> result_key)
  **  ((( &( "result_data" ) )) # Int  |-> result_data)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "smallest" ) )) # Int  |-> smallest)
  **  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_entail_wit_1 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z)  (PreH1 : (1 <= n)),
  (store_heap key data S_before n )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key: (@list Z))  (before_data: (@list Z))  (popped: (Z * Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z)  (PreH1 : (1 <= n)),
  (store_heap key data S_before n )
|--
  EX (before_key: (@list Z))  (before_data: (@list Z))  (popped: (Z * Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
).

Definition pop_entail_wit_2 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n )) (PreH4 : (PrefixMinimum before_key before_data n popped )) (PreH5 : (multiset_minimum S_before popped )),
  (IntArray.full data n before_data )
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ ((Znth 0 before_key 0) = (item_key (popped_2))) ”
  &&  “ ((Znth 0 before_data 0) = (item_data (popped_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (IntArray.full key n before_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n )) (PreH4 : (PrefixMinimum before_key before_data n popped )) (PreH5 : (multiset_minimum S_before popped )),
  TT && emp 
|--
  EX (popped_2: (Z * Z)) ,
  “ ((Znth 0 before_key 0) = (item_key (popped_2))) ”
  &&  “ ((Znth 0 before_data 0) = (item_data (popped_2))) ”
  &&  “ (PrefixMinimum before_key before_data n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  emp
).

Definition pop_entail_wit_3 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n )) (PreH7 : (PrefixMinimum before_key before_data n popped )) (PreH8 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (popped_2: (Z * Z)) ,
  “ (n = 1) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) 0 )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n )) (PreH7 : (PrefixMinimum before_key before_data n popped )) (PreH8 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (popped_2: (Z * Z)) ,
  “ (n = 1) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) 0 )
).

Definition pop_entail_wit_4 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n <> 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n )) (PreH7 : (PrefixMinimum before_key before_data n popped )) (PreH8 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (IntArray.full key n before_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n <> 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n )) (PreH7 : (PrefixMinimum before_key before_data n popped )) (PreH8 : (multiset_minimum S_before popped )),
  TT && emp 
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  emp
).

Definition pop_entail_wit_4_split_goal_1 :=
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n <> 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 <= n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (heap_representation S_before before_key before_data n )) (PreH7 : (PrefixMinimum before_key before_data n popped )) (PreH8 : (multiset_minimum S_before popped )),
  ((n - 1 ) <= INT_MAX)
.

Definition pop_entail_wit_5 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full data n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_data 0)) (before_data)) )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key: (@list Z))  (current_data: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ (0 <= ((0 * 2 ) + 1 )) ”
  &&  “ (((0 * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key current_data n 0 ) ”
  &&  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ (0 <= ((0 * 2 ) + 1 )) ”
  &&  “ (((0 * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_data 0)) (before_data)) n 0 ) ”
  &&  emp
).

Definition pop_entail_wit_6 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key_2: (@list Z))  (current_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) = ((idx * 2 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) = (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) = ((idx * 2 ) + 1 )) ”
  &&  “ (0 <= ((idx * 2 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) < (n - 1 )) ”
  &&  “ (0 <= (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx ) ”
  &&  (IntArray.full key n current_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (0 <= (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) <= (n - 1 )) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx ) ”
  &&  emp
).

Definition pop_entail_wit_7_1 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right current_key 0) < (Znth left current_key 0))) (PreH2 : (right < (n - 1 ))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : (0 <= idx)) (PreH8 : (idx < (n - 1 ))) (PreH9 : (left = ((idx * 2 ) + 1 ))) (PreH10 : (right = (left + 1 ))) (PreH11 : (smallest = left)) (PreH12 : (0 <= left)) (PreH13 : (left < (n - 1 ))) (PreH14 : (0 <= right)) (PreH15 : (right <= (n - 1 ))) (PreH16 : (heap_representation S_before before_key before_data n )) (PreH17 : (PrefixMinimum before_key before_data n popped )) (PreH18 : (multiset_minimum S_before popped )) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key_2: (@list Z))  (current_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key_2 (n - 1 ) idx right ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx ) ”
  &&  (IntArray.full key n current_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right current_key 0) < (Znth left current_key 0))) (PreH2 : (right < (n - 1 ))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : (0 <= idx)) (PreH8 : (idx < (n - 1 ))) (PreH9 : (left = ((idx * 2 ) + 1 ))) (PreH10 : (right = (left + 1 ))) (PreH11 : (smallest = left)) (PreH12 : (0 <= left)) (PreH13 : (left < (n - 1 ))) (PreH14 : (0 <= right)) (PreH15 : (right <= (n - 1 ))) (PreH16 : (heap_representation S_before before_key before_data n )) (PreH17 : (PrefixMinimum before_key before_data n popped )) (PreH18 : (multiset_minimum S_before popped )) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx (left + 1 ) ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx ) ”
  &&  emp
).

Definition pop_entail_wit_7_2 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right >= (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (smallest = left)) (PreH11 : (0 <= left)) (PreH12 : (left < (n - 1 ))) (PreH13 : (0 <= right)) (PreH14 : (right <= (n - 1 ))) (PreH15 : (heap_representation S_before before_key before_data n )) (PreH16 : (PrefixMinimum before_key before_data n popped )) (PreH17 : (multiset_minimum S_before popped )) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key_2: (@list Z))  (current_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key_2 (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx ) ”
  &&  (IntArray.full key n current_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right >= (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (smallest = left)) (PreH11 : (0 <= left)) (PreH12 : (left < (n - 1 ))) (PreH13 : (0 <= right)) (PreH14 : (right <= (n - 1 ))) (PreH15 : (heap_representation S_before before_key before_data n )) (PreH16 : (PrefixMinimum before_key before_data n popped )) (PreH17 : (multiset_minimum S_before popped )) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx left ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx ) ”
  &&  emp
).

Definition pop_entail_wit_7_3 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right current_key 0) >= (Znth left current_key 0))) (PreH2 : (right < (n - 1 ))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : (0 <= idx)) (PreH8 : (idx < (n - 1 ))) (PreH9 : (left = ((idx * 2 ) + 1 ))) (PreH10 : (right = (left + 1 ))) (PreH11 : (smallest = left)) (PreH12 : (0 <= left)) (PreH13 : (left < (n - 1 ))) (PreH14 : (0 <= right)) (PreH15 : (right <= (n - 1 ))) (PreH16 : (heap_representation S_before before_key before_data n )) (PreH17 : (PrefixMinimum before_key before_data n popped )) (PreH18 : (multiset_minimum S_before popped )) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key_2: (@list Z))  (current_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key_2 (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n idx ) ”
  &&  (IntArray.full key n current_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth right current_key 0) >= (Znth left current_key 0))) (PreH2 : (right < (n - 1 ))) (PreH3 : (result_key = (item_key (popped)))) (PreH4 : (result_data = (item_data (popped)))) (PreH5 : (1 < n)) (PreH6 : (n <= heap_capacity)) (PreH7 : (0 <= idx)) (PreH8 : (idx < (n - 1 ))) (PreH9 : (left = ((idx * 2 ) + 1 ))) (PreH10 : (right = (left + 1 ))) (PreH11 : (smallest = left)) (PreH12 : (0 <= left)) (PreH13 : (left < (n - 1 ))) (PreH14 : (0 <= right)) (PreH15 : (right <= (n - 1 ))) (PreH16 : (heap_representation S_before before_key before_data n )) (PreH17 : (PrefixMinimum before_key before_data n popped )) (PreH18 : (multiset_minimum S_before popped )) (PreH19 : (PopLoopState before_key before_data current_key current_data n idx )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx left ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key current_data n idx ) ”
  &&  emp
).

Definition pop_entail_wit_8 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) <= (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key_2: (@list Z))  (current_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (n - 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= (n - 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ ((Znth idx current_key_2 0) <= (Znth smallest current_key_2 0)) ”
  &&  “ (PopSelectedChild current_key_2 (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopReadyState before_key_2 before_data_2 current_key_2 current_data_2 n popped_2 ) ”
  &&  (IntArray.full key n current_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) <= (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (0 <= ((idx * 2 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) < (n - 1 )) ”
  &&  “ (0 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= (n - 1 )) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopReadyState before_key_2 before_data_2 current_key current_data n popped ) ”
  &&  emp
).

Definition pop_entail_wit_9 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full data n ((@replace_Znth Z) (smallest) ((Znth idx current_data 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_data 0)) (current_data)))) )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z))  (current_key_2: (@list Z))  (current_data_2: (@list Z))  (popped_2: (Z * Z)) ,
  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (0 <= ((smallest * 2 ) + 1 )) ”
  &&  “ (((smallest * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped_2 ) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 current_key_2 current_data_2 n smallest ) ”
  &&  (IntArray.full key n current_key_2 )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data_2 )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
) \/
(
forall (S_before: (@multiset (Z * Z))) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  TT && emp 
|--
  EX (before_key_2: (@list Z))  (before_data_2: (@list Z)) ,
  “ ((item_data (popped)) = (item_data (popped))) ”
  &&  “ (0 <= ((smallest * 2 ) + 1 )) ”
  &&  “ (((smallest * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key_2 before_data_2 n ) ”
  &&  “ (PrefixMinimum before_key_2 before_data_2 n popped ) ”
  &&  “ (PopLoopState before_key_2 before_data_2 ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) ((@replace_Znth Z) (smallest) ((Znth idx current_data 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_data 0)) (current_data)))) n smallest ) ”
  &&  emp
).

Definition pop_return_wit_1 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) >= (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped_2: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped_2))) ”
  &&  “ (data_out_v = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) (n - 1 ) )
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) >= (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (0 <= ((idx * 2 ) + 1 ))) (PreH9 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH10 : (heap_representation S_before before_key before_data n )) (PreH11 : (PrefixMinimum before_key before_data n popped )) (PreH12 : (multiset_minimum S_before popped )) (PreH13 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (popped_2: (Z * Z)) ,
  “ (result_data = (item_data (popped_2))) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) (n - 1 ) )
).

Definition pop_return_wit_2 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (left = ((idx * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (0 <= left)) (PreH10 : (left < (n - 1 ))) (PreH11 : (0 <= right)) (PreH12 : (right <= (n - 1 ))) (PreH13 : (0 <= smallest)) (PreH14 : (smallest < (n - 1 ))) (PreH15 : ((Znth idx current_key 0) <= (Znth smallest current_key 0))) (PreH16 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH17 : (heap_representation S_before before_key before_data n )) (PreH18 : (PrefixMinimum before_key before_data n popped )) (PreH19 : (multiset_minimum S_before popped )) (PreH20 : (PopReadyState before_key before_data current_key current_data n popped )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped_2: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped_2))) ”
  &&  “ (data_out_v = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) (n - 1 ) )
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (left = ((idx * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (0 <= left)) (PreH10 : (left < (n - 1 ))) (PreH11 : (0 <= right)) (PreH12 : (right <= (n - 1 ))) (PreH13 : (0 <= smallest)) (PreH14 : (smallest < (n - 1 ))) (PreH15 : ((Znth idx current_key 0) <= (Znth smallest current_key 0))) (PreH16 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH17 : (heap_representation S_before before_key before_data n )) (PreH18 : (PrefixMinimum before_key before_data n popped )) (PreH19 : (multiset_minimum S_before popped )) (PreH20 : (PopReadyState before_key before_data current_key current_data n popped )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
|--
  EX (popped_2: (Z * Z)) ,
  “ (result_data = (item_data (popped_2))) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) (n - 1 ) )
).

Definition pop_return_wit_3 :=
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (multiset_minimum S_before popped )),
  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped)) 0 )
  **  ((data_out) # Int  |-> result_data)
  **  ((key_out) # Int  |-> result_key)
|--
  EX (popped_2: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped_2))) ”
  &&  “ (data_out_v = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) (n - 1 ) )
) \/
(
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (n = 1)) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (multiset_minimum S_before popped )),
  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped)) 0 )
|--
  EX (popped_2: (Z * Z)) ,
  “ (result_data = (item_data (popped_2))) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_key = (item_key (popped_2))) ”
  &&  “ (result_data = (item_data (popped_2))) ”
  &&  “ (multiset_minimum S_before popped_2 ) ”
  &&  (store_heap key data ((@multiset_remove (Z * Z)) (S_before) (popped_2)) (n - 1 ) )
).

Definition pop_partial_solve_wit_1 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n )) (PreH4 : (PrefixMinimum before_key before_data n popped )) (PreH5 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (((key + (0 * sizeof(INT)))) # Int  |-> (Znth 0 before_key 0))
  **  (IntArray.missing_i key 0 0 n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_2 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before_key before_data n )) (PreH4 : (PrefixMinimum before_key before_data n popped )) (PreH5 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (((data + (0 * sizeof(INT)))) # Int  |-> (Znth 0 before_data 0))
  **  (IntArray.missing_i data 0 0 n before_data )
  **  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_3 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (((key + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) before_key 0))
  **  (IntArray.missing_i key (n - 1 ) 0 n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_4 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full key n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (((key + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key 0 0 n before_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_5 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n before_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (((data + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) before_data 0))
  **  (IntArray.missing_i data (n - 1 ) 0 n before_data )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_6 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= (n - 1 ))) (PreH6 : ((n - 1 ) < n)) (PreH7 : ((n - 1 ) <= INT_MAX)) (PreH8 : (heap_representation S_before before_key before_data n )) (PreH9 : (PrefixMinimum before_key before_data n popped )) (PreH10 : (multiset_minimum S_before popped )),
  (IntArray.full data n before_data )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  (((data + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data 0 0 n before_data )
  **  (IntArray.full key n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before_key 0)) (before_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_7 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (smallest = left)) (PreH11 : (0 <= left)) (PreH12 : (left < (n - 1 ))) (PreH13 : (0 <= right)) (PreH14 : (right <= (n - 1 ))) (PreH15 : (heap_representation S_before before_key before_data n )) (PreH16 : (PrefixMinimum before_key before_data n popped )) (PreH17 : (multiset_minimum S_before popped )) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (right < (n - 1 )) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (smallest = left) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (n - 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= (n - 1 )) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (right * sizeof(INT)))) # Int  |-> (Znth right current_key 0))
  **  (IntArray.missing_i key right 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_8 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (right < (n - 1 ))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (smallest = left)) (PreH11 : (0 <= left)) (PreH12 : (left < (n - 1 ))) (PreH13 : (0 <= right)) (PreH14 : (right <= (n - 1 ))) (PreH15 : (heap_representation S_before before_key before_data n )) (PreH16 : (PrefixMinimum before_key before_data n popped )) (PreH17 : (multiset_minimum S_before popped )) (PreH18 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (right < (n - 1 )) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (smallest = left) ”
  &&  “ (0 <= left) ”
  &&  “ (left < (n - 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= (n - 1 )) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (left * sizeof(INT)))) # Int  |-> (Znth left current_key 0))
  **  (IntArray.missing_i key left 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_9 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (left = ((idx * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (0 <= smallest)) (PreH10 : (smallest < (n - 1 ))) (PreH11 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH12 : (heap_representation S_before before_key before_data n )) (PreH13 : (PrefixMinimum before_key before_data n popped )) (PreH14 : (multiset_minimum S_before popped )) (PreH15 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (idx * sizeof(INT)))) # Int  |-> (Znth idx current_key 0))
  **  (IntArray.missing_i key idx 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_10 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : (result_key = (item_key (popped)))) (PreH2 : (result_data = (item_data (popped)))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (0 <= idx)) (PreH6 : (idx < (n - 1 ))) (PreH7 : (left = ((idx * 2 ) + 1 ))) (PreH8 : (right = (left + 1 ))) (PreH9 : (0 <= smallest)) (PreH10 : (smallest < (n - 1 ))) (PreH11 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH12 : (heap_representation S_before before_key before_data n )) (PreH13 : (PrefixMinimum before_key before_data n popped )) (PreH14 : (multiset_minimum S_before popped )) (PreH15 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest current_key 0))
  **  (IntArray.missing_i key smallest 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_11 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (idx * sizeof(INT)))) # Int  |-> (Znth idx current_key 0))
  **  (IntArray.missing_i key idx 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_12 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest current_key 0))
  **  (IntArray.missing_i key smallest 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_13 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key idx 0 n current_key )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_14 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n ((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((key + (smallest * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key smallest 0 n ((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_15 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.full data n current_data )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((data + (idx * sizeof(INT)))) # Int  |-> (Znth idx current_data 0))
  **  (IntArray.missing_i data idx 0 n current_data )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_16 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full data n current_data )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int  |-> (Znth smallest current_data 0))
  **  (IntArray.missing_i data smallest 0 n current_data )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_17 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full data n current_data )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((data + (idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data idx 0 n current_data )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Definition pop_partial_solve_wit_18 :=
forall (S_before: (@multiset (Z * Z))) (key: Z) (data: Z) (n: Z) (data_out: Z) (key_out: Z) (before_key: (@list Z)) (before_data: (@list Z)) (current_key: (@list Z)) (current_data: (@list Z)) (popped: (Z * Z)) (result_key: Z) (result_data: Z) (idx: Z) (left: Z) (right: Z) (smallest: Z)  (PreH1 : ((Znth idx current_key 0) > (Znth smallest current_key 0))) (PreH2 : (result_key = (item_key (popped)))) (PreH3 : (result_data = (item_data (popped)))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (0 <= idx)) (PreH7 : (idx < (n - 1 ))) (PreH8 : (left = ((idx * 2 ) + 1 ))) (PreH9 : (right = (left + 1 ))) (PreH10 : (0 <= smallest)) (PreH11 : (smallest < (n - 1 ))) (PreH12 : (PopSelectedChild current_key (n - 1 ) idx smallest )) (PreH13 : (heap_representation S_before before_key before_data n )) (PreH14 : (PrefixMinimum before_key before_data n popped )) (PreH15 : (multiset_minimum S_before popped )) (PreH16 : (PopLoopState before_key before_data current_key current_data n idx )),
  (IntArray.full data n ((@replace_Znth Z) (idx) ((Znth smallest current_data 0)) (current_data)) )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
|--
  “ ((Znth idx current_key 0) > (Znth smallest current_key 0)) ”
  &&  “ (result_key = (item_key (popped))) ”
  &&  “ (result_data = (item_data (popped))) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= smallest) ”
  &&  “ (smallest < (n - 1 )) ”
  &&  “ (PopSelectedChild current_key (n - 1 ) idx smallest ) ”
  &&  “ (heap_representation S_before before_key before_data n ) ”
  &&  “ (PrefixMinimum before_key before_data n popped ) ”
  &&  “ (multiset_minimum S_before popped ) ”
  &&  “ (PopLoopState before_key before_data current_key current_data n idx ) ”
  &&  (((data + (smallest * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i data smallest 0 n ((@replace_Znth Z) (idx) ((Znth smallest current_data 0)) (current_data)) )
  **  (IntArray.full key n ((@replace_Znth Z) (smallest) ((Znth idx current_key 0)) (((@replace_Znth Z) (idx) ((Znth smallest current_key 0)) (current_key)))) )
  **  (IntArray.undef_seg key n heap_capacity )
  **  (IntArray.undef_seg data n heap_capacity )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)
.

Module Type VC_Correct.


Axiom proof_of_push_safety_wit_1 : push_safety_wit_1.
Axiom proof_of_push_safety_wit_2 : push_safety_wit_2.
Axiom proof_of_push_safety_wit_3 : push_safety_wit_3.
Axiom proof_of_push_safety_wit_4 : push_safety_wit_4.
Axiom proof_of_push_safety_wit_5 : push_safety_wit_5.
Axiom proof_of_push_entail_wit_1 : push_entail_wit_1.
Axiom proof_of_push_entail_wit_2 : push_entail_wit_2.
Axiom proof_of_push_entail_wit_3 : push_entail_wit_3.
Axiom proof_of_push_entail_wit_4 : push_entail_wit_4.
Axiom proof_of_push_entail_wit_5 : push_entail_wit_5.
Axiom proof_of_push_return_wit_1 : push_return_wit_1.
Axiom proof_of_push_return_wit_2 : push_return_wit_2.
Axiom proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1.
Axiom proof_of_push_partial_solve_wit_2 : push_partial_solve_wit_2.
Axiom proof_of_push_partial_solve_wit_3 : push_partial_solve_wit_3.
Axiom proof_of_push_partial_solve_wit_4 : push_partial_solve_wit_4.
Axiom proof_of_push_partial_solve_wit_5 : push_partial_solve_wit_5.
Axiom proof_of_push_partial_solve_wit_6 : push_partial_solve_wit_6.
Axiom proof_of_push_partial_solve_wit_7 : push_partial_solve_wit_7.
Axiom proof_of_push_partial_solve_wit_8 : push_partial_solve_wit_8.
Axiom proof_of_push_partial_solve_wit_9 : push_partial_solve_wit_9.
Axiom proof_of_push_partial_solve_wit_10 : push_partial_solve_wit_10.
Axiom proof_of_push_partial_solve_wit_11 : push_partial_solve_wit_11.
Axiom proof_of_push_partial_solve_wit_12 : push_partial_solve_wit_12.
Axiom proof_of_build_safety_wit_1 : build_safety_wit_1.
Axiom proof_of_build_safety_wit_2 : build_safety_wit_2.
Axiom proof_of_build_safety_wit_3 : build_safety_wit_3.
Axiom proof_of_build_safety_wit_4 : build_safety_wit_4.
Axiom proof_of_build_safety_wit_5 : build_safety_wit_5.
Axiom proof_of_build_safety_wit_6 : build_safety_wit_6.
Axiom proof_of_build_safety_wit_7 : build_safety_wit_7.
Axiom proof_of_build_safety_wit_8 : build_safety_wit_8.
Axiom proof_of_build_safety_wit_9 : build_safety_wit_9.
Axiom proof_of_build_safety_wit_10 : build_safety_wit_10.
Axiom proof_of_build_safety_wit_11 : build_safety_wit_11.
Axiom proof_of_build_entail_wit_1 : build_entail_wit_1.
Axiom proof_of_build_entail_wit_2 : build_entail_wit_2.
Axiom proof_of_build_entail_wit_3 : build_entail_wit_3.
Axiom proof_of_build_entail_wit_4 : build_entail_wit_4.
Axiom proof_of_build_entail_wit_5 : build_entail_wit_5.
Axiom proof_of_build_entail_wit_6_1 : build_entail_wit_6_1.
Axiom proof_of_build_entail_wit_6_2 : build_entail_wit_6_2.
Axiom proof_of_build_return_wit_1 : build_return_wit_1.
Axiom proof_of_build_return_wit_2 : build_return_wit_2.
Axiom proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1.
Axiom proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2.
Axiom proof_of_build_partial_solve_wit_3 : build_partial_solve_wit_3.
Axiom proof_of_build_partial_solve_wit_4 : build_partial_solve_wit_4.
Axiom proof_of_build_partial_solve_wit_5 : build_partial_solve_wit_5.
Axiom proof_of_build_partial_solve_wit_6 : build_partial_solve_wit_6.
Axiom proof_of_build_partial_solve_wit_7 : build_partial_solve_wit_7.
Axiom proof_of_build_partial_solve_wit_8 : build_partial_solve_wit_8.
Axiom proof_of_build_partial_solve_wit_9 : build_partial_solve_wit_9.
Axiom proof_of_build_partial_solve_wit_10 : build_partial_solve_wit_10.
Axiom proof_of_build_partial_solve_wit_11 : build_partial_solve_wit_11.
Axiom proof_of_build_partial_solve_wit_12 : build_partial_solve_wit_12.
Axiom proof_of_pop_safety_wit_1 : pop_safety_wit_1.
Axiom proof_of_pop_safety_wit_2 : pop_safety_wit_2.
Axiom proof_of_pop_safety_wit_3 : pop_safety_wit_3.
Axiom proof_of_pop_safety_wit_4 : pop_safety_wit_4.
Axiom proof_of_pop_safety_wit_5 : pop_safety_wit_5.
Axiom proof_of_pop_safety_wit_6 : pop_safety_wit_6.
Axiom proof_of_pop_safety_wit_7 : pop_safety_wit_7.
Axiom proof_of_pop_safety_wit_8 : pop_safety_wit_8.
Axiom proof_of_pop_safety_wit_9 : pop_safety_wit_9.
Axiom proof_of_pop_safety_wit_10 : pop_safety_wit_10.
Axiom proof_of_pop_safety_wit_11 : pop_safety_wit_11.
Axiom proof_of_pop_safety_wit_12 : pop_safety_wit_12.
Axiom proof_of_pop_safety_wit_13 : pop_safety_wit_13.
Axiom proof_of_pop_safety_wit_14 : pop_safety_wit_14.
Axiom proof_of_pop_safety_wit_15 : pop_safety_wit_15.
Axiom proof_of_pop_safety_wit_16 : pop_safety_wit_16.
Axiom proof_of_pop_safety_wit_17 : pop_safety_wit_17.
Axiom proof_of_pop_safety_wit_18 : pop_safety_wit_18.
Axiom proof_of_pop_safety_wit_19 : pop_safety_wit_19.
Axiom proof_of_pop_safety_wit_20 : pop_safety_wit_20.
Axiom proof_of_pop_safety_wit_21 : pop_safety_wit_21.
Axiom proof_of_pop_safety_wit_22 : pop_safety_wit_22.
Axiom proof_of_pop_safety_wit_23 : pop_safety_wit_23.
Axiom proof_of_pop_safety_wit_24 : pop_safety_wit_24.
Axiom proof_of_pop_entail_wit_1 : pop_entail_wit_1.
Axiom proof_of_pop_entail_wit_2 : pop_entail_wit_2.
Axiom proof_of_pop_entail_wit_3 : pop_entail_wit_3.
Axiom proof_of_pop_entail_wit_4 : pop_entail_wit_4.
Axiom proof_of_pop_entail_wit_5 : pop_entail_wit_5.
Axiom proof_of_pop_entail_wit_6 : pop_entail_wit_6.
Axiom proof_of_pop_entail_wit_7_1 : pop_entail_wit_7_1.
Axiom proof_of_pop_entail_wit_7_2 : pop_entail_wit_7_2.
Axiom proof_of_pop_entail_wit_7_3 : pop_entail_wit_7_3.
Axiom proof_of_pop_entail_wit_8 : pop_entail_wit_8.
Axiom proof_of_pop_entail_wit_9 : pop_entail_wit_9.
Axiom proof_of_pop_return_wit_1 : pop_return_wit_1.
Axiom proof_of_pop_return_wit_2 : pop_return_wit_2.
Axiom proof_of_pop_return_wit_3 : pop_return_wit_3.
Axiom proof_of_pop_partial_solve_wit_1 : pop_partial_solve_wit_1.
Axiom proof_of_pop_partial_solve_wit_2 : pop_partial_solve_wit_2.
Axiom proof_of_pop_partial_solve_wit_3 : pop_partial_solve_wit_3.
Axiom proof_of_pop_partial_solve_wit_4 : pop_partial_solve_wit_4.
Axiom proof_of_pop_partial_solve_wit_5 : pop_partial_solve_wit_5.
Axiom proof_of_pop_partial_solve_wit_6 : pop_partial_solve_wit_6.
Axiom proof_of_pop_partial_solve_wit_7 : pop_partial_solve_wit_7.
Axiom proof_of_pop_partial_solve_wit_8 : pop_partial_solve_wit_8.
Axiom proof_of_pop_partial_solve_wit_9 : pop_partial_solve_wit_9.
Axiom proof_of_pop_partial_solve_wit_10 : pop_partial_solve_wit_10.
Axiom proof_of_pop_partial_solve_wit_11 : pop_partial_solve_wit_11.
Axiom proof_of_pop_partial_solve_wit_12 : pop_partial_solve_wit_12.
Axiom proof_of_pop_partial_solve_wit_13 : pop_partial_solve_wit_13.
Axiom proof_of_pop_partial_solve_wit_14 : pop_partial_solve_wit_14.
Axiom proof_of_pop_partial_solve_wit_15 : pop_partial_solve_wit_15.
Axiom proof_of_pop_partial_solve_wit_16 : pop_partial_solve_wit_16.
Axiom proof_of_pop_partial_solve_wit_17 : pop_partial_solve_wit_17.
Axiom proof_of_pop_partial_solve_wit_18 : pop_partial_solve_wit_18.

End VC_Correct.
