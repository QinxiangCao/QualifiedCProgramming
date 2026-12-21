From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort Require Export optimized_selection_sort_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort.optimized_selection_sort_lib.
Module Export ProgramPredicates := optimized_selection_sort_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module optimized_selection_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (optimized_selection_sort_result input output ) ”
  &&  (IntArray.full a n output )))
  F.
End WithCEnv.
End optimized_selection_sort.
End Specs.

Module FnPtrSpec.
Module optimized_selection_sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "optimized_selection_sort" ) ) Specs.optimized_selection_sort.default.
End WithCEnv.
End optimized_selection_sort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
