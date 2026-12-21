From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P081_1965C_folding_strip_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_lib.
Module Export ProgramPredicates := P081_1965C_folding_strip_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([i32;  * i8], i32)%ctype
  (fun '((_ as n), (_ as s)) =>
  (“ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> (((Znth i text 0) = 48) \/ ((Znth i text 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as n), (_ as s)) retval =>
  (“ (SpecAlternatingEdges text retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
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
