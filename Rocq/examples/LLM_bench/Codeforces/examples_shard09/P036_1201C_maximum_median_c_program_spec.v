From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P036_1201C_maximum_median_c_program.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.
Module Export ProgramPredicates := P036_1201C_maximum_median_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i64], i64)%ctype
  (fun '((_ as a), ((_ as n), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), ((_ as n), (_ as k))) retval =>
  (EX (a_after: (@list Z)) ,
  “ (Spec k values retval ) ”
  &&  “ (Permutation values a_after ) ”
  &&  (IntArray.full a n a_after )))
  F.
End WithCEnv.
End solver.
Module cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64], i64)%ctype :=
  fun F =>
ALL (sorted: (@list Z)),
HoareFun ([ * i32; i32; i64], i64)%ctype
  (fun '((_ as a), ((_ as n), (_ as m))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000))) ”
  &&  (IntArray.full a n sorted )))
  (fun '((_ as a), ((_ as n), (_ as m))) retval =>
  (“ (retval = (MedianRaiseCost (sorted) (m))) ”
  &&  (IntArray.full a n sorted )))
  F.
End WithCEnv.
End cost.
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
Module cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cost" ) ) Specs.cost.default.
End WithCEnv.
End cost.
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
