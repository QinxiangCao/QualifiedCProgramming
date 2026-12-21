From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P024_1102C_doors_breaking_and_repairing_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.
Module Export ProgramPredicates := P024_1102C_doors_breaking_and_repairing_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (durability: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) =>
  (“ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000))) ”
  &&  “ (n = ((@Zlength Z) (durability))) ”
  &&  (IntArray.full a n durability )))
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) retval =>
  (“ (Spec x y durability retval ) ”
  &&  (IntArray.full a n durability )))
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
