From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P043_649C_pechat_uslovii_c_program.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.
Module Export ProgramPredicates := P043_649C_pechat_uslovii_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64; i64], i32)%ctype :=
  fun F =>
ALL (page_counts: (@list Z)),
HoareFun ([ * i32; i32; i64; i64], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) =>
  (“ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000))) ”
  &&  “ (n = ((@Zlength Z) (page_counts))) ”
  &&  (IntArray.full a n page_counts )))
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) retval =>
  (EX (pages_after: (@list Z)) ,
  “ (Spec page_counts x y retval ) ”
  &&  “ (Permutation page_counts pages_after ) ”
  &&  (IntArray.full a n pages_after )))
  F.
End WithCEnv.
End solver.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End WithCEnv.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End WithCEnv.
End quicksort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
