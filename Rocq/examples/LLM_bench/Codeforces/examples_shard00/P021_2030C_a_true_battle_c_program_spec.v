From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P021_2030C_a_true_battle_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P021_2030C_a_true_battle_lib.
Module Export ProgramPredicates := P021_2030C_a_true_battle_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i8; i32], i32)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((Znth i values 0) = 48) \/ ((Znth i values 0) = 49))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (values) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )))
  (fun '((_ as s), (_ as n)) retval =>
  (“ (Spec values retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (values) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )))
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
