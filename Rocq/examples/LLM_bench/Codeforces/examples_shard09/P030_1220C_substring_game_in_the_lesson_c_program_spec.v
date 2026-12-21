From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P030_1220C_substring_game_in_the_lesson_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_lib.
Module Export ProgramPredicates := P030_1220C_substring_game_in_the_lesson_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i8], void)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32;  * i8], void)%ctype
  (fun '((_ as s), ((_ as n), (_ as win))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.undef_full win n )))
  (fun '((_ as s), ((_ as n), (_ as win))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec text out ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full win n out )))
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
