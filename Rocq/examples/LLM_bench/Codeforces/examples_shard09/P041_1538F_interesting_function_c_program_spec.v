From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P041_1538F_interesting_function_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib.
Module Export ProgramPredicates := P041_1538F_interesting_function_c_program.RecordPredicates(naive_C_Rules).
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
  &&  “ (l < r) ”
  &&  “ (r <= 1000000000) ”
  &&  emp))
  (fun '((_ as l), (_ as r)) retval =>
  (“ (Spec l r retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module changed_upto.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1111111111) ”
  &&  “ (DecimalPrefixTotal x retval ) ”
  &&  emp))
  F.
End WithCEnv.
End changed_upto.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module changed_upto.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "changed_upto" ) ) Specs.changed_upto.default.
End WithCEnv.
End changed_upto.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
