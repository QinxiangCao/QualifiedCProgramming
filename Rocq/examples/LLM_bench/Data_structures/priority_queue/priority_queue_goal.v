From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_lib.
Local Open Scope sac.

Module Specs.
Module heap_sort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as heap), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  (IntArray.full heap n input )))
  (fun '((_ as heap), (_ as n)) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (Permutation input output ) ”
  &&  “ (increasing output ) ”
  &&  (IntArray.full heap n output )))
  F.
End heap_sort.
Module pop.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (S_before: (@multiset Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as heap), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  (store_heap heap S_before n )))
  (fun '((_ as heap), (_ as n)) retval =>
  (“ (multiset_maximum S_before retval ) ”
  &&  (store_heap heap ((@multiset_remove Z) (S_before) (retval)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )))
  F.
End pop.
Module build.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as heap), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  (IntArray.full heap n input )))
  (fun '((_ as heap), (_ as n)) (_ : unit) =>
  ((store_heap heap ((@list_to_multiset Z) (input)) n )))
  F.
End build.
Module push.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (S_before: (@multiset Z)),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as heap), ((_ as n), (_ as x))) =>
  (“ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  (store_heap heap S_before n )
  **  (IntArray.undef_seg heap n (n + 1 ) )))
  (fun '((_ as heap), ((_ as n), (_ as x))) (_ : unit) =>
  ((store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )))
  F.
End push.
End Specs.

Module FnPtrSpec.
Module heap_sort.
Definition default : Assertion :=
  func_ptr_spec ( &( "heap_sort" ) ) Specs.heap_sort.default.
End heap_sort.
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
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 <= child)) (PreH4 : (child <= n)) (PreH5 : (PushSource written S_before n x )) (PreH6 : (PushLoopState written current n child x )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full heap (n + 1 ) current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition push_safety_wit_2 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full heap (n + 1 ) current )
|--
  “ (((child - 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition push_safety_wit_3 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full heap (n + 1 ) current )
|--
  “ ((child - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (child - 1 )) ”
.

Definition push_safety_wit_4 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full heap (n + 1 ) current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition push_safety_wit_5 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  ((( &( "parent" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "child" ) )) # Int  |-> child)
  **  (IntArray.full heap (n + 1 ) current )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition push_entail_wit_1 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)),
  (((heap + (n * sizeof(INT)))) # Int  |-> x)
  **  (store_heap heap S_before n )
|--
  EX (written: (@list Z))  (current: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n n x ) ”
  &&  (IntArray.full heap (n + 1 ) current )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (0 <= n)) (PreH4 : (n < heap_capacity)),
  (((heap + (n * sizeof(INT)))) # Int  |-> x)
  **  (store_heap heap S_before n )
|--
  EX (written: (@list Z))  (current: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n n x ) ”
  &&  (IntArray.full heap (n + 1 ) current )
).

Definition push_entail_wit_2 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  EX (written_2: (@list Z))  (current_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) <= n) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (PushSource written_2 S_before n x ) ”
  &&  “ (PushLoopState written_2 current_2 n child x ) ”
  &&  (IntArray.full heap (n + 1 ) current_2 )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child > 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  TT && emp 
|--
  EX (written_2: (@list Z)) ,
  “ (0 < child) ”
  &&  “ (0 <= ((child - 1 ) ÷ 2 )) ”
  &&  “ (((child - 1 ) ÷ 2 ) < child) ”
  &&  “ (((child - 1 ) ÷ 2 ) <= n) ”
  &&  “ (((child - 1 ) ÷ 2 ) = (heap_parent (child))) ”
  &&  “ (PushSource written_2 S_before n x ) ”
  &&  “ (PushLoopState written_2 current n child x ) ”
  &&  emp
).

Definition push_entail_wit_3 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) < (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) ((@replace_Znth Z) (child) ((Znth parent current 0)) (((@replace_Znth Z) (parent) ((Znth child current 0)) (current)))) )
|--
  EX (written_2: (@list Z))  (current_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent <= n) ”
  &&  “ (PushSource written_2 S_before n x ) ”
  &&  “ (PushLoopState written_2 current_2 n parent x ) ”
  &&  (IntArray.full heap (n + 1 ) current_2 )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) < (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  TT && emp 
|--
  EX (written_2: (@list Z)) ,
  “ (PushSource written_2 S_before n x ) ”
  &&  “ (PushLoopState written_2 ((@replace_Znth Z) (child) ((Znth (heap_parent (child)) current 0)) (((@replace_Znth Z) ((heap_parent (child))) ((Znth child current 0)) (current)))) n (heap_parent (child)) x ) ”
  &&  emp
).

Definition push_return_wit_1 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  (store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  (store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )
).

Definition push_return_wit_1_split_goal_spatial :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z)  (PreH1 : (child <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 <= child)) (PreH5 : (child <= n)) (PreH6 : (PushSource written S_before n x )) (PreH7 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  (store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )
.

Definition push_return_wit_2 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) >= (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  (store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) >= (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  (store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )
).

Definition push_return_wit_2_split_goal_spatial :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) >= (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  (store_heap heap ((@multiset_insert Z) (S_before) (x)) (n + 1 ) )
.

Definition push_partial_solve_wit_1 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)),
  (store_heap heap S_before n )
  **  (IntArray.undef_seg heap n (n + 1 ) )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  (((heap + (n * sizeof(INT)))) # Int  |->_)
  **  (store_heap heap S_before n )
.

Definition push_partial_solve_wit_2 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource written S_before n x )) (PreH10 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n child x ) ”
  &&  (((heap + (parent * sizeof(INT)))) # Int  |-> (Znth parent current 0))
  **  (IntArray.missing_i heap parent 0 (n + 1 ) current )
.

Definition push_partial_solve_wit_3 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < heap_capacity)) (PreH3 : (0 < child)) (PreH4 : (child <= n)) (PreH5 : (0 <= parent)) (PreH6 : (parent < child)) (PreH7 : (parent <= n)) (PreH8 : (parent = (heap_parent (child)))) (PreH9 : (PushSource written S_before n x )) (PreH10 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n child x ) ”
  &&  (((heap + (child * sizeof(INT)))) # Int  |-> (Znth child current 0))
  **  (IntArray.missing_i heap child 0 (n + 1 ) current )
.

Definition push_partial_solve_wit_4 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) < (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  “ ((Znth parent current 0) < (Znth child current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n child x ) ”
  &&  (((heap + (parent * sizeof(INT)))) # Int  |-> (Znth parent current 0))
  **  (IntArray.missing_i heap parent 0 (n + 1 ) current )
.

Definition push_partial_solve_wit_5 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) < (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  “ ((Znth parent current 0) < (Znth child current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n child x ) ”
  &&  (((heap + (child * sizeof(INT)))) # Int  |-> (Znth child current 0))
  **  (IntArray.missing_i heap child 0 (n + 1 ) current )
.

Definition push_partial_solve_wit_6 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) < (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) current )
|--
  “ ((Znth parent current 0) < (Znth child current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n child x ) ”
  &&  (((heap + (parent * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap parent 0 (n + 1 ) current )
.

Definition push_partial_solve_wit_7 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (x: Z) (written: (@list Z)) (current: (@list Z)) (child: Z) (parent: Z)  (PreH1 : ((Znth parent current 0) < (Znth child current 0))) (PreH2 : (0 <= n)) (PreH3 : (n < heap_capacity)) (PreH4 : (0 < child)) (PreH5 : (child <= n)) (PreH6 : (0 <= parent)) (PreH7 : (parent < child)) (PreH8 : (parent <= n)) (PreH9 : (parent = (heap_parent (child)))) (PreH10 : (PushSource written S_before n x )) (PreH11 : (PushLoopState written current n child x )),
  (IntArray.full heap (n + 1 ) ((@replace_Znth Z) (parent) ((Znth child current 0)) (current)) )
|--
  “ ((Znth parent current 0) < (Znth child current 0)) ”
  &&  “ (0 <= n) ”
  &&  “ (n < heap_capacity) ”
  &&  “ (0 < child) ”
  &&  “ (child <= n) ”
  &&  “ (0 <= parent) ”
  &&  “ (parent < child) ”
  &&  “ (parent <= n) ”
  &&  “ (parent = (heap_parent (child))) ”
  &&  “ (PushSource written S_before n x ) ”
  &&  “ (PushLoopState written current n child x ) ”
  &&  (((heap + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap child 0 (n + 1 ) ((@replace_Znth Z) (parent) ((Znth child current 0)) (current)) )
.

(*----- Function build -----*)

Definition build_safety_wit_1 :=
forall (input: (@list Z)) (heap: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (input)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heap n input )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_safety_wit_2 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (input)) = n)),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full heap n input )
|--
  “ False ”
.

Definition build_safety_wit_3 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap ((@multiset_insert Z) (S_prefix) (x)) (i + 1 ) )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_safety_wit_4 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap ((@multiset_insert Z) (S_prefix) (x)) (i + 1 ) )
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_entail_wit_1 :=
forall (input: (@list Z)) (heap: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (input)) = n)),
  (IntArray.full heap n input )
|--
  (“ (n = 0) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  (IntArray.full heap n input ))
  ||
  (EX (S_prefix: (@multiset Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildPrefixState S_prefix input 1 ) ”
  &&  (store_heap heap S_prefix 1 )
  **  (IntArray.seg heap 1 n ((@sublist Z) (1) (n) (input)) ))
.

Definition build_entail_wit_2 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (IntArray.seg heap i n ((@sublist Z) (i) (n) (input)) )
  **  (store_heap heap S_prefix i )
|--
  EX (S_prefix_2: (@multiset Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (input)) 0) = (Znth i input 0)) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 input i ) ”
  &&  (store_heap heap S_prefix_2 i )
  **  (IntArray.undef_seg heap i (i + 1 ) )
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
) \/
(
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (IntArray.seg heap i n ((@sublist Z) (i) (n) (input)) )
  **  (store_heap heap S_prefix i )
|--
  EX (S_prefix_2: (@multiset Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth (i - i ) ((@sublist Z) (i) (n) (input)) 0) = (Znth i input 0)) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 input i ) ”
  &&  (store_heap heap S_prefix_2 i )
  **  (IntArray.undef_seg heap i (i + 1 ) )
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
).

Definition build_entail_wit_3 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap ((@multiset_insert Z) (S_prefix) (x)) (i + 1 ) )
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  EX (S_prefix_2: (@multiset Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildPrefixState S_prefix_2 input (i + 1 ) ) ”
  &&  (store_heap heap S_prefix_2 (i + 1 ) )
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
) \/
(
forall (input: (@list Z)) (n: Z) (S_prefix: (@multiset Z)) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  TT && emp 
|--
  EX (S_prefix_2: (@multiset Z)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (input))) ”
  &&  “ (BuildPrefixState ((@multiset_insert Z) (S_prefix) ((Znth i input 0))) input (i + 1 ) ) ”
  &&  emp
).

Definition build_return_wit_1 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (input)) = n)),
  (IntArray.full heap n input )
|--
  (store_heap heap ((@list_to_multiset Z) (input)) n )
) \/
(
forall (input: (@list Z)) (heap: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (input)) = n)),
  (IntArray.full heap n input )
|--
  (store_heap heap ((@list_to_multiset Z) (input)) n )
).

Definition build_return_wit_1_split_goal_spatial :=
forall (input: (@list Z)) (heap: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = 0)) (PreH3 : (i = 1)) (PreH4 : (((@Zlength Z) (input)) = n)),
  (IntArray.full heap n input )
|--
  (store_heap heap ((@list_to_multiset Z) (input)) n )
.

Definition build_return_wit_2 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap S_prefix i )
  **  (IntArray.seg heap i n ((@sublist Z) (i) (n) (input)) )
|--
  (store_heap heap ((@list_to_multiset Z) (input)) n )
) \/
(
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap S_prefix i )
  **  (IntArray.seg heap i n ((@sublist Z) (i) (n) (input)) )
|--
  (store_heap heap ((@list_to_multiset Z) (input)) n )
).

Definition build_return_wit_2_split_goal_spatial :=
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap S_prefix i )
  **  (IntArray.seg heap i n ((@sublist Z) (i) (n) (input)) )
|--
  (store_heap heap ((@list_to_multiset Z) (input)) n )
.

Definition build_partial_solve_wit_1 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap S_prefix i )
  **  (IntArray.seg heap i n ((@sublist Z) (i) (n) (input)) )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildPrefixState S_prefix input i ) ”
  &&  (((heap + (i * sizeof(INT)))) # Int  |-> (Znth (i - i ) ((@sublist Z) (i) (n) (input)) 0))
  **  (IntArray.missing_i heap i i n ((@sublist Z) (i) (n) (input)) )
  **  (store_heap heap S_prefix i )
.

Definition build_partial_solve_wit_2 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (S_prefix: (@multiset Z)) (i: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input 0))) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (BuildPrefixState S_prefix input i )),
  (store_heap heap S_prefix i )
  **  (IntArray.undef_seg heap i (i + 1 ) )
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
|--
  “ (0 <= i) ”
  &&  “ (i < heap_capacity) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (x = (Znth i input 0)) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (BuildPrefixState S_prefix input i ) ”
  &&  (store_heap heap S_prefix i )
  **  (IntArray.undef_seg heap i (i + 1 ) )
  **  (IntArray.seg heap (i + 1 ) n ((@sublist Z) ((i + 1 )) (n) (input)) )
.

(*----- Function pop -----*)

Definition pop_safety_wit_1 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before n )) (PreH4 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH5 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH6 : (multiset_maximum S_before (Znth 0 before 0) )),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full heap n before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_2 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before n )) (PreH4 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH5 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH6 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
  **  ((( &( "ret" ) )) # Int  |-> (Znth 0 before 0))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_3 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
  **  ((( &( "ret" ) )) # Int  |-> (Znth 0 before 0))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_4 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
  **  ((( &( "ret" ) )) # Int  |-> (Znth 0 before 0))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_5 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
  **  ((( &( "ret" ) )) # Int  |-> (Znth 0 before 0))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_6 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  ((( &( "idx" ) )) # Int  |->_)
  **  (IntArray.full heap n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before 0)) (before)) )
  **  ((( &( "ret" ) )) # Int  |-> (Znth 0 before 0))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition pop_safety_wit_7 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (0 <= ((idx * 2 ) + 1 ))) (PreH11 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_8 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (0 <= ((idx * 2 ) + 1 ))) (PreH11 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (((idx * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((idx * 2 ) + 1 )) ”
.

Definition pop_safety_wit_9 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (0 <= ((idx * 2 ) + 1 ))) (PreH11 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ ((idx * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx * 2 )) ”
.

Definition pop_safety_wit_10 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (0 <= ((idx * 2 ) + 1 ))) (PreH11 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pop_safety_wit_11 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (0 <= ((idx * 2 ) + 1 ))) (PreH11 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_12 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (0 <= ((idx * 2 ) + 1 ))) (PreH11 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH12 : (PopLoopState before current n idx )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_13 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (((idx * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((idx * 2 ) + 1 )) ”
.

Definition pop_safety_wit_14 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ ((idx * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx * 2 )) ”
.

Definition pop_safety_wit_15 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition pop_safety_wit_16 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_17 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ ((((idx * 2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((idx * 2 ) + 1 ) + 1 )) ”
.

Definition pop_safety_wit_18 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_safety_wit_19 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "largest" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "right" ) )) # Int  |-> (((idx * 2 ) + 1 ) + 1 ))
  **  ((( &( "left" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition pop_safety_wit_20 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  ((( &( "largest" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "right" ) )) # Int  |-> (((idx * 2 ) + 1 ) + 1 ))
  **  ((( &( "left" ) )) # Int  |-> ((idx * 2 ) + 1 ))
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (IntArray.full heap n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition pop_entail_wit_1 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)),
  (store_heap heap S_before n )
|--
  EX (before: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n (Znth 0 before 0) ) ”
  &&  “ ((Znth 0 before 0) = (multiset_max (S_before))) ”
  &&  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  (IntArray.full heap n before )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)),
  (store_heap heap S_before n )
|--
  EX (before: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n (Znth 0 before 0) ) ”
  &&  “ ((Znth 0 before 0) = (multiset_max (S_before))) ”
  &&  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  (IntArray.full heap n before )
).

Definition pop_entail_wit_2 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n ((@replace_Znth Z) (0) ((Znth (n - 1 ) before 0)) (before)) )
|--
  EX (before_2: (@list Z))  (current: (@list Z)) ,
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ ((Znth 0 before 0) = (Znth 0 before_2 0)) ”
  &&  “ ((Znth 0 before 0) = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before_2 n ) ”
  &&  “ (PrefixMaximum before_2 n (Znth 0 before 0) ) ”
  &&  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (n - 1 )) ”
  &&  “ (0 <= ((0 * 2 ) + 1 )) ”
  &&  “ (((0 * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (PopLoopState before_2 current n 0 ) ”
  &&  (IntArray.full heap n current )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  TT && emp 
|--
  “ (PopLoopState before ((@replace_Znth Z) (0) ((Znth (n - 1 ) before 0)) (before)) n 0 ) ”
  &&  emp
).

Definition pop_entail_wit_2_split_goal_1 :=
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (PopLoopState before ((@replace_Znth Z) (0) ((Znth (n - 1 ) before 0)) (before)) n 0 )
.

Definition pop_entail_wit_3_1 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((Znth ((idx * 2 ) + 1 ) current 0) < (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH3 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth 0 before 0))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n )) (PreH9 : (PrefixMaximum before n ret )) (PreH10 : (multiset_maximum S_before ret )) (PreH11 : (0 <= idx)) (PreH12 : (idx < (n - 1 ))) (PreH13 : (0 <= ((idx * 2 ) + 1 ))) (PreH14 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before_2 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before_2 n ) ”
  &&  “ (PrefixMaximum before_2 n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) = ((idx * 2 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) = (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ (0 <= (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 )) ”
  &&  “ (PopSelectedChild current_2 (n - 1 ) idx (((idx * 2 ) + 1 ) + 1 ) ) ”
  &&  “ (PopLoopState before_2 current_2 n idx ) ”
  &&  (IntArray.full heap n current_2 )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((Znth ((idx * 2 ) + 1 ) current 0) < (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH3 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth 0 before 0))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n )) (PreH9 : (PrefixMaximum before n ret )) (PreH10 : (multiset_maximum S_before ret )) (PreH11 : (0 <= idx)) (PreH12 : (idx < (n - 1 ))) (PreH13 : (0 <= ((idx * 2 ) + 1 ))) (PreH14 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx )),
  TT && emp 
|--
  “ (PopSelectedChild current (n - 1 ) idx (((idx * 2 ) + 1 ) + 1 ) ) ”
  &&  emp
).

Definition pop_entail_wit_3_1_split_goal_1 :=
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((Znth ((idx * 2 ) + 1 ) current 0) < (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH3 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth 0 before 0))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n )) (PreH9 : (PrefixMaximum before n ret )) (PreH10 : (multiset_maximum S_before ret )) (PreH11 : (0 <= idx)) (PreH12 : (idx < (n - 1 ))) (PreH13 : (0 <= ((idx * 2 ) + 1 ))) (PreH14 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx )),
  (PopSelectedChild current (n - 1 ) idx (((idx * 2 ) + 1 ) + 1 ) )
.

Definition pop_entail_wit_3_2 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((((idx * 2 ) + 1 ) + 1 ) >= (n - 1 ))) (PreH2 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth 0 before 0))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n )) (PreH8 : (PrefixMaximum before n ret )) (PreH9 : (multiset_maximum S_before ret )) (PreH10 : (0 <= idx)) (PreH11 : (idx < (n - 1 ))) (PreH12 : (0 <= ((idx * 2 ) + 1 ))) (PreH13 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before_2 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before_2 n ) ”
  &&  “ (PrefixMaximum before_2 n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) = ((idx * 2 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) = (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ (0 <= ((idx * 2 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) < (n - 1 )) ”
  &&  “ (PopSelectedChild current_2 (n - 1 ) idx ((idx * 2 ) + 1 ) ) ”
  &&  “ (PopLoopState before_2 current_2 n idx ) ”
  &&  (IntArray.full heap n current_2 )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((((idx * 2 ) + 1 ) + 1 ) >= (n - 1 ))) (PreH2 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth 0 before 0))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n )) (PreH8 : (PrefixMaximum before n ret )) (PreH9 : (multiset_maximum S_before ret )) (PreH10 : (0 <= idx)) (PreH11 : (idx < (n - 1 ))) (PreH12 : (0 <= ((idx * 2 ) + 1 ))) (PreH13 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx )),
  TT && emp 
|--
  “ (PopSelectedChild current (n - 1 ) idx ((idx * 2 ) + 1 ) ) ”
  &&  emp
).

Definition pop_entail_wit_3_2_split_goal_1 :=
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((((idx * 2 ) + 1 ) + 1 ) >= (n - 1 ))) (PreH2 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth 0 before 0))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n )) (PreH8 : (PrefixMaximum before n ret )) (PreH9 : (multiset_maximum S_before ret )) (PreH10 : (0 <= idx)) (PreH11 : (idx < (n - 1 ))) (PreH12 : (0 <= ((idx * 2 ) + 1 ))) (PreH13 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx )),
  (PopSelectedChild current (n - 1 ) idx ((idx * 2 ) + 1 ) )
.

Definition pop_entail_wit_3_3 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((Znth ((idx * 2 ) + 1 ) current 0) >= (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH3 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth 0 before 0))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n )) (PreH9 : (PrefixMaximum before n ret )) (PreH10 : (multiset_maximum S_before ret )) (PreH11 : (0 <= idx)) (PreH12 : (idx < (n - 1 ))) (PreH13 : (0 <= ((idx * 2 ) + 1 ))) (PreH14 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before_2 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before_2 n ) ”
  &&  “ (PrefixMaximum before_2 n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) = ((idx * 2 ) + 1 )) ”
  &&  “ ((((idx * 2 ) + 1 ) + 1 ) = (((idx * 2 ) + 1 ) + 1 )) ”
  &&  “ (0 <= ((idx * 2 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) < (n - 1 )) ”
  &&  “ (PopSelectedChild current_2 (n - 1 ) idx ((idx * 2 ) + 1 ) ) ”
  &&  “ (PopLoopState before_2 current_2 n idx ) ”
  &&  (IntArray.full heap n current_2 )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((Znth ((idx * 2 ) + 1 ) current 0) >= (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH3 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth 0 before 0))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n )) (PreH9 : (PrefixMaximum before n ret )) (PreH10 : (multiset_maximum S_before ret )) (PreH11 : (0 <= idx)) (PreH12 : (idx < (n - 1 ))) (PreH13 : (0 <= ((idx * 2 ) + 1 ))) (PreH14 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx )),
  TT && emp 
|--
  “ (PopSelectedChild current (n - 1 ) idx ((idx * 2 ) + 1 ) ) ”
  &&  emp
).

Definition pop_entail_wit_3_3_split_goal_1 :=
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((Znth ((idx * 2 ) + 1 ) current 0) >= (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))) (PreH2 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH3 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH4 : (1 < n)) (PreH5 : (n <= heap_capacity)) (PreH6 : (ret = (Znth 0 before 0))) (PreH7 : (ret = (multiset_max (S_before)))) (PreH8 : (heap_representation S_before before n )) (PreH9 : (PrefixMaximum before n ret )) (PreH10 : (multiset_maximum S_before ret )) (PreH11 : (0 <= idx)) (PreH12 : (idx < (n - 1 ))) (PreH13 : (0 <= ((idx * 2 ) + 1 ))) (PreH14 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH15 : (PopLoopState before current n idx )),
  (PopSelectedChild current (n - 1 ) idx ((idx * 2 ) + 1 ) )
.

Definition pop_entail_wit_4 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n ((@replace_Znth Z) (largest) ((Znth idx current 0)) (((@replace_Znth Z) (idx) ((Znth largest current 0)) (current)))) )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before_2 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before_2 n ) ”
  &&  “ (PrefixMaximum before_2 n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (0 <= ((largest * 2 ) + 1 )) ”
  &&  “ (((largest * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (PopLoopState before_2 current_2 n largest ) ”
  &&  (IntArray.full heap n current_2 )
) \/
(
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  TT && emp 
|--
  “ (PopLoopState before ((@replace_Znth Z) (largest) ((Znth idx current 0)) (((@replace_Znth Z) (idx) ((Znth largest current 0)) (current)))) n largest ) ”
  &&  “ (((largest * 2 ) + 1 ) <= INT_MAX) ”
  &&  emp
).

Definition pop_entail_wit_4_split_goal_1 :=
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (PopLoopState before ((@replace_Znth Z) (largest) ((Znth idx current 0)) (((@replace_Znth Z) (idx) ((Znth largest current 0)) (current)))) n largest )
.

Definition pop_entail_wit_4_split_goal_2 :=
forall (S_before: (@multiset Z)) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (((largest * 2 ) + 1 ) <= INT_MAX)
.

Definition pop_return_wit_1 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) >= (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ (multiset_maximum S_before ret ) ”
  &&  (store_heap heap ((@multiset_remove Z) (S_before) (ret)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) >= (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  (store_heap heap ((@multiset_remove Z) (S_before) (ret)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
).

Definition pop_return_wit_1_split_goal_spatial :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : (((idx * 2 ) + 1 ) >= (n - 1 ))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (0 <= ((idx * 2 ) + 1 ))) (PreH12 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH13 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  (store_heap heap ((@multiset_remove Z) (S_before) (ret)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
.

Definition pop_return_wit_2 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) >= (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ (multiset_maximum S_before ret ) ”
  &&  (store_heap heap ((@multiset_remove Z) (S_before) (ret)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) >= (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  (store_heap heap ((@multiset_remove Z) (S_before) (ret)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
).

Definition pop_return_wit_2_split_goal_spatial :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) >= (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  (store_heap heap ((@multiset_remove Z) (S_before) (ret)) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
.

Definition pop_return_wit_3 :=
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
|--
  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  (store_heap heap ((@multiset_remove Z) (S_before) ((Znth 0 before 0))) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
) \/
(
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
|--
  (store_heap heap ((@multiset_remove Z) (S_before) ((Znth 0 before 0))) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
).

Definition pop_return_wit_3_split_goal_spatial :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
|--
  (store_heap heap ((@multiset_remove Z) (S_before) ((Znth 0 before 0))) (n - 1 ) )
  **  (IntArray.undef_seg heap (n - 1 ) n )
.

Definition pop_partial_solve_wit_1 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (heap_representation S_before before n )) (PreH4 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH5 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH6 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
|--
  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n (Znth 0 before 0) ) ”
  &&  “ ((Znth 0 before 0) = (multiset_max (S_before))) ”
  &&  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  (((heap + (0 * sizeof(INT)))) # Int  |-> (Znth 0 before 0))
  **  (IntArray.missing_i heap 0 0 n before )
.

Definition pop_partial_solve_wit_2 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
|--
  “ (n <> 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n (Znth 0 before 0) ) ”
  &&  “ ((Znth 0 before 0) = (multiset_max (S_before))) ”
  &&  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  (((heap + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) before 0))
  **  (IntArray.missing_i heap (n - 1 ) 0 n before )
.

Definition pop_partial_solve_wit_3 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z))  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (heap_representation S_before before n )) (PreH5 : (PrefixMaximum before n (Znth 0 before 0) )) (PreH6 : ((Znth 0 before 0) = (multiset_max (S_before)))) (PreH7 : (multiset_maximum S_before (Znth 0 before 0) )),
  (IntArray.full heap n before )
|--
  “ (n <> 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n (Znth 0 before 0) ) ”
  &&  “ ((Znth 0 before 0) = (multiset_max (S_before))) ”
  &&  “ (multiset_maximum S_before (Znth 0 before 0) ) ”
  &&  (((heap + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap 0 0 n before )
.

Definition pop_partial_solve_wit_4 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH2 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth 0 before 0))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n )) (PreH8 : (PrefixMaximum before n ret )) (PreH9 : (multiset_maximum S_before ret )) (PreH10 : (0 <= idx)) (PreH11 : (idx < (n - 1 ))) (PreH12 : (0 <= ((idx * 2 ) + 1 ))) (PreH13 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) < (n - 1 )) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (0 <= ((idx * 2 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (((idx * 2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((idx * 2 ) + 1 ) current 0))
  **  (IntArray.missing_i heap ((idx * 2 ) + 1 ) 0 n current )
.

Definition pop_partial_solve_wit_5 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z)  (PreH1 : ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 ))) (PreH2 : (((idx * 2 ) + 1 ) < (n - 1 ))) (PreH3 : (1 < n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (ret = (Znth 0 before 0))) (PreH6 : (ret = (multiset_max (S_before)))) (PreH7 : (heap_representation S_before before n )) (PreH8 : (PrefixMaximum before n ret )) (PreH9 : (multiset_maximum S_before ret )) (PreH10 : (0 <= idx)) (PreH11 : (idx < (n - 1 ))) (PreH12 : (0 <= ((idx * 2 ) + 1 ))) (PreH13 : (((idx * 2 ) + 1 ) <= INT_MAX)) (PreH14 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ ((((idx * 2 ) + 1 ) + 1 ) < (n - 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) < (n - 1 )) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (0 <= ((idx * 2 ) + 1 )) ”
  &&  “ (((idx * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + ((((idx * 2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((idx * 2 ) + 1 ) + 1 ) current 0))
  **  (IntArray.missing_i heap (((idx * 2 ) + 1 ) + 1 ) 0 n current )
.

Definition pop_partial_solve_wit_6 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (left = ((idx * 2 ) + 1 ))) (PreH11 : (right = (left + 1 ))) (PreH12 : (0 <= largest)) (PreH13 : (largest < (n - 1 ))) (PreH14 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH15 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (PopSelectedChild current (n - 1 ) idx largest ) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (idx * sizeof(INT)))) # Int  |-> (Znth idx current 0))
  **  (IntArray.missing_i heap idx 0 n current )
.

Definition pop_partial_solve_wit_7 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : (1 < n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (ret = (Znth 0 before 0))) (PreH4 : (ret = (multiset_max (S_before)))) (PreH5 : (heap_representation S_before before n )) (PreH6 : (PrefixMaximum before n ret )) (PreH7 : (multiset_maximum S_before ret )) (PreH8 : (0 <= idx)) (PreH9 : (idx < (n - 1 ))) (PreH10 : (left = ((idx * 2 ) + 1 ))) (PreH11 : (right = (left + 1 ))) (PreH12 : (0 <= largest)) (PreH13 : (largest < (n - 1 ))) (PreH14 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH15 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (PopSelectedChild current (n - 1 ) idx largest ) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (largest * sizeof(INT)))) # Int  |-> (Znth largest current 0))
  **  (IntArray.missing_i heap largest 0 n current )
.

Definition pop_partial_solve_wit_8 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ ((Znth idx current 0) < (Znth largest current 0)) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (PopSelectedChild current (n - 1 ) idx largest ) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (idx * sizeof(INT)))) # Int  |-> (Znth idx current 0))
  **  (IntArray.missing_i heap idx 0 n current )
.

Definition pop_partial_solve_wit_9 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ ((Znth idx current 0) < (Znth largest current 0)) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (PopSelectedChild current (n - 1 ) idx largest ) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (largest * sizeof(INT)))) # Int  |-> (Znth largest current 0))
  **  (IntArray.missing_i heap largest 0 n current )
.

Definition pop_partial_solve_wit_10 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n current )
|--
  “ ((Znth idx current 0) < (Znth largest current 0)) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (PopSelectedChild current (n - 1 ) idx largest ) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap idx 0 n current )
.

Definition pop_partial_solve_wit_11 :=
forall (S_before: (@multiset Z)) (heap: Z) (n: Z) (before: (@list Z)) (current: (@list Z)) (ret: Z) (idx: Z) (left: Z) (right: Z) (largest: Z)  (PreH1 : ((Znth idx current 0) < (Znth largest current 0))) (PreH2 : (1 < n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (ret = (Znth 0 before 0))) (PreH5 : (ret = (multiset_max (S_before)))) (PreH6 : (heap_representation S_before before n )) (PreH7 : (PrefixMaximum before n ret )) (PreH8 : (multiset_maximum S_before ret )) (PreH9 : (0 <= idx)) (PreH10 : (idx < (n - 1 ))) (PreH11 : (left = ((idx * 2 ) + 1 ))) (PreH12 : (right = (left + 1 ))) (PreH13 : (0 <= largest)) (PreH14 : (largest < (n - 1 ))) (PreH15 : (PopSelectedChild current (n - 1 ) idx largest )) (PreH16 : (PopLoopState before current n idx )),
  (IntArray.full heap n ((@replace_Znth Z) (idx) ((Znth largest current 0)) (current)) )
|--
  “ ((Znth idx current 0) < (Znth largest current 0)) ”
  &&  “ (1 < n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (ret = (Znth 0 before 0)) ”
  &&  “ (ret = (multiset_max (S_before))) ”
  &&  “ (heap_representation S_before before n ) ”
  &&  “ (PrefixMaximum before n ret ) ”
  &&  “ (multiset_maximum S_before ret ) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx < (n - 1 )) ”
  &&  “ (left = ((idx * 2 ) + 1 )) ”
  &&  “ (right = (left + 1 )) ”
  &&  “ (0 <= largest) ”
  &&  “ (largest < (n - 1 )) ”
  &&  “ (PopSelectedChild current (n - 1 ) idx largest ) ”
  &&  “ (PopLoopState before current n idx ) ”
  &&  (((heap + (largest * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i heap largest 0 n ((@replace_Znth Z) (idx) ((Znth largest current 0)) (current)) )
.

(*----- Function heap_sort -----*)

Definition heap_sort_safety_wit_1 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@multiset_size Z) (active)) = i)) (PreH7 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH8 : (HeapSortState input active suffix )),
  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_heap heap active i )
  **  (IntArray.seg heap i n suffix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition heap_sort_safety_wit_2 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (multiset_maximum active retval )) (PreH2 : (i > 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Z) (active)) = i)) (PreH9 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH10 : (HeapSortState input active suffix )),
  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  (IntArray.undef_seg heap (i - 1 ) i )
  **  ((( &( "extracted" ) )) # Int  |-> retval)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap i n suffix )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition heap_sort_safety_wit_3 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (multiset_maximum active retval )) (PreH2 : (i > 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Z) (active)) = i)) (PreH9 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH10 : (HeapSortState input active suffix )),
  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  (IntArray.undef_seg heap (i - 1 ) i )
  **  ((( &( "extracted" ) )) # Int  |-> retval)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap i n suffix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_sort_safety_wit_4 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (multiset_maximum active retval )) (PreH2 : (i > 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Z) (active)) = i)) (PreH9 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH10 : (HeapSortState input active suffix )),
  (((heap + ((i - 1 ) * sizeof(INT)))) # Int  |-> retval)
  **  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  ((( &( "extracted" ) )) # Int  |-> retval)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap i n suffix )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition heap_sort_safety_wit_5 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (multiset_maximum active retval )) (PreH2 : (i > 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Z) (active)) = i)) (PreH9 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH10 : (HeapSortState input active suffix )),
  (((heap + ((i - 1 ) * sizeof(INT)))) # Int  |-> retval)
  **  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  ((( &( "extracted" ) )) # Int  |-> retval)
  **  ((( &( "heap" ) )) # Ptr  |-> heap)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg heap i n suffix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition heap_sort_entail_wit_1 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (input)) = n)),
  (store_heap heap ((@list_to_multiset Z) (input)) n )
|--
  EX (active: (@multiset Z))  (suffix: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (((@multiset_size Z) (active)) = n) ”
  &&  “ (((@Zlength Z) (suffix)) = (n - n )) ”
  &&  “ (HeapSortState input active suffix ) ”
  &&  (store_heap heap active n )
  **  (IntArray.seg heap n n suffix )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (input)) = n)),
  TT && emp 
|--
  EX (active: (@multiset Z)) ,
  “ (((@Zlength Z) (input)) <= ((@Zlength Z) (input))) ”
  &&  “ (((@multiset_size Z) (((@list_to_multiset Z) (input)))) = ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = (((@Zlength Z) (input)) - ((@Zlength Z) (input)) )) ”
  &&  “ (HeapSortState input ((@list_to_multiset Z) (input)) (@nil Z) ) ”
  &&  emp
).

Definition heap_sort_entail_wit_2 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (multiset_maximum active retval )) (PreH2 : (i > 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Z) (active)) = i)) (PreH9 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH10 : (HeapSortState input active suffix )),
  (((heap + ((i - 1 ) * sizeof(INT)))) # Int  |-> retval)
  **  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  (IntArray.seg heap i n suffix )
|--
  EX (active_2: (@multiset Z))  (suffix_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (((@multiset_size Z) (active_2)) = (i - 1 )) ”
  &&  “ (((@Zlength Z) (suffix_2)) = (n - (i - 1 ) )) ”
  &&  “ (HeapSortState input active_2 suffix_2 ) ”
  &&  (store_heap heap active_2 (i - 1 ) )
  **  (IntArray.seg heap (i - 1 ) n suffix_2 )
) \/
(
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (multiset_maximum active retval )) (PreH4 : (i > 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= heap_capacity)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@multiset_size Z) (active)) = i)) (PreH11 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH12 : (HeapSortState input active suffix )),
  (((heap + ((i - 1 ) * sizeof(INT)))) # Int  |-> retval)
  **  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  (IntArray.seg heap i n suffix )
|--
  EX (active_2: (@multiset Z))  (suffix_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (((@multiset_size Z) (active_2)) = (i - 1 )) ”
  &&  “ (((@Zlength Z) (suffix_2)) = (n - (i - 1 ) )) ”
  &&  “ (HeapSortState input active_2 suffix_2 ) ”
  &&  (store_heap heap active_2 (i - 1 ) )
  **  (IntArray.seg heap (i - 1 ) n suffix_2 )
).

Definition heap_sort_return_wit_1 :=
(
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@multiset_size Z) (active)) = i)) (PreH8 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH9 : (HeapSortState input active suffix )),
  (store_heap heap active i )
  **  (IntArray.seg heap i n suffix )
|--
  EX (output: (@list Z)) ,
  “ (Permutation input output ) ”
  &&  “ (increasing output ) ”
  &&  (IntArray.full heap n output )
) \/
(
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@multiset_size Z) (active)) = i)) (PreH8 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH9 : (HeapSortState input active suffix )),
  (store_heap heap active i )
  **  (IntArray.seg heap i n suffix )
|--
  EX (output: (@list Z)) ,
  “ (Permutation input output ) ”
  &&  “ (increasing output ) ”
  &&  (IntArray.full heap n output )
).

Definition heap_sort_partial_solve_wit_1 :=
forall (input: (@list Z)) (heap: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= heap_capacity)) (PreH3 : (((@Zlength Z) (input)) = n)),
  (IntArray.full heap n input )
|--
  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  (IntArray.full heap n input )
.

Definition heap_sort_partial_solve_wit_2 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= heap_capacity)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@multiset_size Z) (active)) = i)) (PreH8 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH9 : (HeapSortState input active suffix )),
  (store_heap heap active i )
  **  (IntArray.seg heap i n suffix )
|--
  “ (1 <= i) ”
  &&  “ (i <= heap_capacity) ”
  &&  “ (i > 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@multiset_size Z) (active)) = i) ”
  &&  “ (((@Zlength Z) (suffix)) = (n - i )) ”
  &&  “ (HeapSortState input active suffix ) ”
  &&  (store_heap heap active i )
  **  (IntArray.seg heap i n suffix )
.

Definition heap_sort_partial_solve_wit_3 :=
forall (input: (@list Z)) (heap: Z) (n: Z) (active: (@multiset Z)) (suffix: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (multiset_maximum active retval )) (PreH2 : (i > 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= heap_capacity)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@multiset_size Z) (active)) = i)) (PreH9 : (((@Zlength Z) (suffix)) = (n - i ))) (PreH10 : (HeapSortState input active suffix )),
  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  (IntArray.undef_seg heap (i - 1 ) i )
  **  (IntArray.seg heap i n suffix )
|--
  “ (multiset_maximum active retval ) ”
  &&  “ (i > 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= heap_capacity) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@multiset_size Z) (active)) = i) ”
  &&  “ (((@Zlength Z) (suffix)) = (n - i )) ”
  &&  “ (HeapSortState input active suffix ) ”
  &&  (((heap + ((i - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (store_heap heap ((@multiset_remove Z) (active) (retval)) (i - 1 ) )
  **  (IntArray.seg heap i n suffix )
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
Axiom proof_of_push_return_wit_1 : push_return_wit_1.
Axiom proof_of_push_return_wit_2 : push_return_wit_2.
Axiom proof_of_push_partial_solve_wit_1 : push_partial_solve_wit_1.
Axiom proof_of_push_partial_solve_wit_2 : push_partial_solve_wit_2.
Axiom proof_of_push_partial_solve_wit_3 : push_partial_solve_wit_3.
Axiom proof_of_push_partial_solve_wit_4 : push_partial_solve_wit_4.
Axiom proof_of_push_partial_solve_wit_5 : push_partial_solve_wit_5.
Axiom proof_of_push_partial_solve_wit_6 : push_partial_solve_wit_6.
Axiom proof_of_push_partial_solve_wit_7 : push_partial_solve_wit_7.
Axiom proof_of_build_safety_wit_1 : build_safety_wit_1.
Axiom proof_of_build_safety_wit_2 : build_safety_wit_2.
Axiom proof_of_build_safety_wit_3 : build_safety_wit_3.
Axiom proof_of_build_safety_wit_4 : build_safety_wit_4.
Axiom proof_of_build_entail_wit_1 : build_entail_wit_1.
Axiom proof_of_build_entail_wit_2 : build_entail_wit_2.
Axiom proof_of_build_entail_wit_3 : build_entail_wit_3.
Axiom proof_of_build_return_wit_1 : build_return_wit_1.
Axiom proof_of_build_return_wit_2 : build_return_wit_2.
Axiom proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1.
Axiom proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2.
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
Axiom proof_of_pop_entail_wit_1 : pop_entail_wit_1.
Axiom proof_of_pop_entail_wit_2 : pop_entail_wit_2.
Axiom proof_of_pop_entail_wit_3_1 : pop_entail_wit_3_1.
Axiom proof_of_pop_entail_wit_3_2 : pop_entail_wit_3_2.
Axiom proof_of_pop_entail_wit_3_3 : pop_entail_wit_3_3.
Axiom proof_of_pop_entail_wit_4 : pop_entail_wit_4.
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
Axiom proof_of_heap_sort_safety_wit_1 : heap_sort_safety_wit_1.
Axiom proof_of_heap_sort_safety_wit_2 : heap_sort_safety_wit_2.
Axiom proof_of_heap_sort_safety_wit_3 : heap_sort_safety_wit_3.
Axiom proof_of_heap_sort_safety_wit_4 : heap_sort_safety_wit_4.
Axiom proof_of_heap_sort_safety_wit_5 : heap_sort_safety_wit_5.
Axiom proof_of_heap_sort_entail_wit_1 : heap_sort_entail_wit_1.
Axiom proof_of_heap_sort_entail_wit_2 : heap_sort_entail_wit_2.
Axiom proof_of_heap_sort_return_wit_1 : heap_sort_return_wit_1.
Axiom proof_of_heap_sort_partial_solve_wit_1 : heap_sort_partial_solve_wit_1.
Axiom proof_of_heap_sort_partial_solve_wit_2 : heap_sort_partial_solve_wit_2.
Axiom proof_of_heap_sort_partial_solve_wit_3 : heap_sort_partial_solve_wit_3.

End VC_Correct.
