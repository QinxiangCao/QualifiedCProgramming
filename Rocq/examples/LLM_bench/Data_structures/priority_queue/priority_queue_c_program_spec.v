From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue Require Export priority_queue_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_lib.
Module Export ProgramPredicates := priority_queue_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module heap_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End heap_sort.
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End pop.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End build.
Module push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End push.
End Specs.

Module FnPtrSpec.
Module heap_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "heap_sort" ) ) Specs.heap_sort.default.
End WithCEnv.
End heap_sort.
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
