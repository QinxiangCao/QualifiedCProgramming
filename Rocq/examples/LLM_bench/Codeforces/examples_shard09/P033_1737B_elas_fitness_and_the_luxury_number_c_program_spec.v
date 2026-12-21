From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P033_1737B_elas_fitness_and_the_luxury_number_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib.
Module Export ProgramPredicates := P033_1737B_elas_fitness_and_the_luxury_number_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as l), (_ as r)) =>
  (“ (1 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= 1000000000000000000) ”
  &&  emp))
  (fun '((_ as l), (_ as r)) retval =>
  (“ (Spec l r retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module count_upto.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 3000000000) ”
  &&  “ (LuxuryCountUpto x retval ) ”
  &&  emp))
  F.
End WithCEnv.
End count_upto.
Module isqrt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun v =>
  (“ (0 <= v) ”
  &&  “ (v <= 1000000000000000000) ”
  &&  emp))
  (fun v retval =>
  (“ (ISqrtSpec v retval ) ”
  &&  emp))
  F.
End WithCEnv.
End isqrt.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module count_upto.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_upto" ) ) Specs.count_upto.default.
End WithCEnv.
End count_upto.
Module isqrt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "isqrt" ) ) Specs.isqrt.default.
End WithCEnv.
End isqrt.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
