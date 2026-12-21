From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P057_1355C_count_triangles_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib.
Module Export ProgramPredicates := P057_1355C_count_triangles_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), ((_ as C), (_ as D)))) =>
  (“ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), ((_ as C), (_ as D)))) retval =>
  (“ (Spec A B C D retval ) ”
  &&  emp))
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
