From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P039_435B_pasha_maximizes_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_lib.
Module Export ProgramPredicates := P039_435B_pasha_maximizes_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32], void)%ctype :=
  fun F =>
ALL (digits: (@list Z)),
HoareFun ([ * i8; i32; i32], void)%ctype
  (fun '((_ as d), ((_ as n), (_ as k))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57))) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (digits) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as d), ((_ as n), (_ as k))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec digits k out ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )))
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
