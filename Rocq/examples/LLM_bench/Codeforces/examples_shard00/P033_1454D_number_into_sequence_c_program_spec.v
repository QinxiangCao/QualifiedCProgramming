From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P033_1454D_number_into_sequence_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.
Module Export ProgramPredicates := P033_1454D_number_into_sequence_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64;  * i64], i32)%ctype :=
  fun F =>
HoareFun ([i64;  * i64], i32)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 10000000000) ”
  &&  (Int64Array.undef_full out 64 )))
  (fun '((_ as n), (_ as out)) retval =>
  (EX (result: (@list Z)) ,
  “ (Spec n result ) ”
  &&  “ (retval = ((@Zlength Z) (result))) ”
  &&  (Int64Array.full out retval result )
  **  (Int64Array.undef_seg out retval 64 )))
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
