From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Data_structures.stack Require Export stack_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.stack.stack_lib.
Module Export ProgramPredicates := stack_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as stack), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  (IntArray.full stack n input )))
  (fun '((_ as stack), (_ as n)) (_ : unit) =>
  ((store_stack stack (sll_from_array (input)) n )))
  F.
End WithCEnv.
End build.
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (top: Z),
ALL (rest: sll),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as stack), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= stack_capacity) ”
  &&  (store_stack stack (sll_cons (top) (rest)) n )))
  (fun '((_ as stack), (_ as n)) retval =>
  (“ (retval = top) ”
  &&  (store_stack stack rest (n - 1 ) )
  **  (IntArray.undef_seg stack (n - 1 ) n )))
  F.
End WithCEnv.
End pop.
Module push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (before: sll),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as stack), ((_ as n), (_ as x))) =>
  (“ (0 <= n) ”
  &&  “ (n < stack_capacity) ”
  &&  (store_stack stack before n )
  **  (IntArray.undef_seg stack n (n + 1 ) )))
  (fun '((_ as stack), ((_ as n), (_ as x))) (_ : unit) =>
  ((store_stack stack (sll_cons (x) (before)) (n + 1 ) )))
  F.
End WithCEnv.
End push.
End Specs.

Module FnPtrSpec.
Module build.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build" ) ) Specs.build.default.
End WithCEnv.
End build.
Module pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pop" ) ) Specs.pop.default.
End WithCEnv.
End pop.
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
