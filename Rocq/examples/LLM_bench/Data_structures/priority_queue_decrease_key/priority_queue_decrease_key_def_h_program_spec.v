From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key Require Export priority_queue_decrease_key_def_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Module Export ProgramPredicates := priority_queue_decrease_key_def_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module pqdk_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pqdk_pop.
Module pqdk_update_or_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pqdk_decrease_key.
Module pqdk_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pqdk_push.
Module pqdk_sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pqdk_sift_down.
Module pqdk_sift_up.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pqdk_sift_up.
End Specs.

Module FnPtrSpec.
Module pqdk_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_pop" ) ) Specs.pqdk_pop.default.
End WithCEnv.
End pqdk_pop.
Module pqdk_update_or_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_update_or_push" ) ) Specs.pqdk_update_or_push.default.
End WithCEnv.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_decrease_key" ) ) Specs.pqdk_decrease_key.default.
End WithCEnv.
End pqdk_decrease_key.
Module pqdk_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_push" ) ) Specs.pqdk_push.default.
End WithCEnv.
End pqdk_push.
Module pqdk_sift_down.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_sift_down" ) ) Specs.pqdk_sift_down.default.
End WithCEnv.
End pqdk_sift_down.
Module pqdk_sift_up.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_sift_up" ) ) Specs.pqdk_sift_up.default.
End WithCEnv.
End pqdk_sift_up.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
