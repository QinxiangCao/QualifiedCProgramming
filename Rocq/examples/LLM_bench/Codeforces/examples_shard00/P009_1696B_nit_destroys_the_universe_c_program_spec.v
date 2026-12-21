From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P009_1696B_nit_destroys_the_universe_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_lib.
Module Export ProgramPredicates := P009_1696B_nit_destroys_the_universe_c_program.RecordPredicates(naive_C_Rules).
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
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((0 <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000))) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 200005 )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec input retval ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.undef_seg a n 200005 )))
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
