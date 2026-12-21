From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P001_1031A_golden_plate_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib.
Module Export ProgramPredicates := P001_1031A_golden_plate_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i64)%ctype
  (fun '((_ as w), ((_ as h), (_ as k))) =>
  (“ (3 <= w) ”
  &&  “ (w <= 100) ”
  &&  “ (3 <= h) ”
  &&  “ (h <= 100) ”
  &&  “ (1 <= k) ”
  &&  “ ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 )) ”
  &&  emp))
  (fun '((_ as w), ((_ as h), (_ as k))) retval =>
  (“ (Spec w h k retval ) ”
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
