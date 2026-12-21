From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P014_1765E_exchange_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P014_1765E_exchange_lib.
Module Export ProgramPredicates := P014_1765E_exchange_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i64)%ctype
  (fun '((_ as n), ((_ as a), (_ as b))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000000) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 50) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 50) ”
  &&  emp))
  (fun '((_ as n), ((_ as a), (_ as b))) retval =>
  (“ (Spec n a b retval ) ”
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
