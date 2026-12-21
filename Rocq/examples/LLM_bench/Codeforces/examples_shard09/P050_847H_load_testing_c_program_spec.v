From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P050_847H_load_testing_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.
Module Export ProgramPredicates := P050_847H_load_testing_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i64;  * i64;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32;  * i64;  * i64;  * i64;  * i64], i64)%ctype
  (fun '((_ as a), ((_ as n), ((_ as inc), ((_ as dec), ((_ as pre), (_ as suf)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full inc n )
  **  (Int64Array.undef_full dec n )
  **  (Int64Array.undef_full pre n )
  **  (Int64Array.undef_full suf n )))
  (fun '((_ as a), ((_ as n), ((_ as inc), ((_ as dec), ((_ as pre), (_ as suf)))))) retval =>
  (“ (Spec values retval ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full_shape inc n )
  **  (Int64Array.full_shape dec n )
  **  (Int64Array.full_shape pre n )
  **  (Int64Array.full_shape suf n )))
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
