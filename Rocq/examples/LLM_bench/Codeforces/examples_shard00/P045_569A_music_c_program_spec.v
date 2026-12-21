From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P045_569A_music_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib.
Module Export ProgramPredicates := P045_569A_music_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i32)%ctype
  (fun '((_ as t), ((_ as s), (_ as q))) =>
  (“ (2 <= q) ”
  &&  “ (q <= 10000) ”
  &&  “ (1 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= 100000) ”
  &&  emp))
  (fun '((_ as t), ((_ as s), (_ as q))) retval =>
  (“ (Spec t s q retval ) ”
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
