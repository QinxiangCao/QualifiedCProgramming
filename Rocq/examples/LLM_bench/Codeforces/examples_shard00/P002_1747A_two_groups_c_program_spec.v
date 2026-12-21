From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P002_1747A_two_groups_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P002_1747A_two_groups_lib.
Module Export ProgramPredicates := P002_1747A_two_groups_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32], i64)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i64; i32], i64)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> (((-1000000000) <= (Znth i input 0)) /\ ((Znth i input 0) <= 1000000000))) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec input retval ) ”
  &&  (Int64Array.full a n input )
  **  (Int64Array.undef_seg a n 100005 )))
  F.
End WithCEnv.
End solver.
Module llabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ ((-100000000000000) <= x) ”
  &&  “ (x <= 100000000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End llabs.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module llabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "llabs" ) ) Specs.llabs.default.
End WithCEnv.
End llabs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
