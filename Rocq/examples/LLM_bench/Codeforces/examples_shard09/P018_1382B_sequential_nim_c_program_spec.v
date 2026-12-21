From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P018_1382B_sequential_nim_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_lib.
Module Export ProgramPredicates := P018_1382B_sequential_nim_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (piles: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i piles 0)) /\ ((Znth i piles 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (piles))) ”
  &&  (IntArray.full a n piles )))
  (fun '((_ as a), (_ as n)) retval =>
  (EX (out: Z) ,
  “ (Spec piles out ) ”
  &&  “ (SolverReturnBridge out retval ) ”
  &&  (IntArray.full a n piles )))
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
