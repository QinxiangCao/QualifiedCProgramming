From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue_index Require Export priority_queue_index_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.
Module Export ProgramPredicates := priority_queue_index_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pop.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End build.
Module push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End push.
End Specs.

Module FnPtrSpec.
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pop" ) ) Specs.pop.default.
End WithCEnv.
End pop.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End WithCEnv.
End build.
Module push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "push" ) ) Specs.push.default.
End WithCEnv.
End push.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
