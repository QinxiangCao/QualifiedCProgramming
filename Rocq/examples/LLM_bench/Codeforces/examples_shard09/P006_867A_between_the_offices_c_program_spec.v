From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P006_867A_between_the_offices_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.
Module Export ProgramPredicates := P006_867A_between_the_offices_c_program.RecordPredicates(naive_C_Rules).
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
ALL (days: (@list Z)),
HoareFun ([ * i8; i32], i32)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (n = ((@Zlength Z) (days))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i days 0) = 83) \/ ((Znth i days 0) = 70))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), (_ as n)) retval =>
  (EX (answer: bool) ,
  “ (Spec days answer ) ”
  &&  “ (VerdictCode answer retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (days) (((@cons Z) (0) ((@nil Z))))) )))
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
