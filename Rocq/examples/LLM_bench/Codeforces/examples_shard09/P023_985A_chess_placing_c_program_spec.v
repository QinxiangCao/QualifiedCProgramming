From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P023_985A_chess_placing_c_program.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.
Module Export ProgramPredicates := P023_985A_chess_placing_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i64)%ctype :=
  fun F =>
ALL (positions: (@list Z)),
HoareFun ([ * i32; i32], i64)%ctype
  (fun '((_ as p), (_ as half)) =>
  (“ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half )))) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  (IntArray.full p half positions )))
  (fun '((_ as p), (_ as half)) retval =>
  (EX (p_after: (@list Z)) ,
  “ (Spec (2 * half ) positions retval ) ”
  &&  “ (Permutation positions p_after ) ”
  &&  (IntArray.full p half p_after )))
  F.
End WithCEnv.
End solver.
Module iabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ ((-100) <= x) ”
  &&  “ (x <= 100) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End iabs.
Module quicksort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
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
Module iabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "iabs" ) ) Specs.iabs.default.
End WithCEnv.
End iabs.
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
