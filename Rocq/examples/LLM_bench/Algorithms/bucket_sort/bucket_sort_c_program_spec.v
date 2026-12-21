From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.bucket_sort Require Export bucket_sort_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_lib.
Module Export ProgramPredicates := bucket_sort_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999999)) input ) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (Permutation input output ) ”
  &&  “ (increasing output ) ”
  &&  (IntArray.full a n output )))
  F.
End WithCEnv.
End sort.
End Specs.

Module FnPtrSpec.
Module sort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort" ) ) Specs.sort.default.
End WithCEnv.
End sort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
