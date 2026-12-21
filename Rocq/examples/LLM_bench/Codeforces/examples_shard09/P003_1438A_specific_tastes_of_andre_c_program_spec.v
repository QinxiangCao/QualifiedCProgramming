From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P003_1438A_specific_tastes_of_andre_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P003_1438A_specific_tastes_of_andre_lib.
Module Export ProgramPredicates := P003_1438A_specific_tastes_of_andre_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  (IntArray.undef_full out n )))
  (fun '((_ as n), (_ as out)) (_ : unit) =>
  (EX (out_spec: (@list Z)) ,
  “ (Spec n out_spec ) ”
  &&  (IntArray.full out n out_spec )))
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
