From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P029_817A_treasure_hunt_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P029_817A_treasure_hunt_lib.
Module Export ProgramPredicates := P029_817A_treasure_hunt_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64; i64; i64], i32)%ctype
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), ((_ as x), (_ as y)))))) =>
  (“ ((-100000) <= x1) ”
  &&  “ (x1 <= 100000) ”
  &&  “ ((-100000) <= y1) ”
  &&  “ (y1 <= 100000) ”
  &&  “ ((-100000) <= x2) ”
  &&  “ (x2 <= 100000) ”
  &&  “ ((-100000) <= y2) ”
  &&  “ (y2 <= 100000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  emp))
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), ((_ as x), (_ as y)))))) retval =>
  (“ (Spec x1 y1 x2 y2 x y retval ) ”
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
