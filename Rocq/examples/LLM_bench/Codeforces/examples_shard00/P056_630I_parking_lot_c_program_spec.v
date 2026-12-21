From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P056_630I_parking_lot_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P056_630I_parking_lot_lib.
Module Export ProgramPredicates := P056_630I_parking_lot_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i64)%ctype :=
  fun F =>
HoareFun ([i32], i64)%ctype
  (fun n =>
  (“ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  emp))
  (fun n retval =>
  (“ (Spec n retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module power4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i64)%ctype :=
  fun F =>
HoareFun ([i32], i64)%ctype
  (fun e =>
  (“ ((-1) <= e) ”
  &&  “ (e <= 27) ”
  &&  emp))
  (fun e retval =>
(orp
  (“ (0 <= e) ”
  &&  “ (retval = (Z.pow (4) (e))) ”
  &&  emp)
  (“ (e = (-1)) ”
  &&  “ (retval = 1) ”
  &&  emp)))
  F.
End WithCEnv.
End power4.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module power4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "power4" ) ) Specs.power4.default.
End WithCEnv.
End power4.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
