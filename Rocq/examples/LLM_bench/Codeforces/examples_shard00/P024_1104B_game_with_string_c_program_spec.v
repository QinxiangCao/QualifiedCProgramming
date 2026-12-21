From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P024_1104B_game_with_string_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_lib.
Module Export ProgramPredicates := P024_1104B_game_with_string_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8], i32)%ctype
  (fun s =>
  (“ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )))
  (fun s retval =>
  (“ (Spec text retval ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )))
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
