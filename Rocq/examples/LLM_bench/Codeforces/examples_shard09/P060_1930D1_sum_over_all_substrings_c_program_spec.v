From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P060_1930D1_sum_over_all_substrings_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.
Module Export ProgramPredicates := P060_1930D1_sum_over_all_substrings_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i64)%ctype :=
  fun F =>
ALL (bits: (@list Z)),
HoareFun ([ * i8; i32], i64)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  (CharArray.full s n bits )))
  (fun '((_ as s), (_ as n)) retval =>
  (“ (Spec bits retval ) ”
  &&  (CharArray.full s n bits )))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
