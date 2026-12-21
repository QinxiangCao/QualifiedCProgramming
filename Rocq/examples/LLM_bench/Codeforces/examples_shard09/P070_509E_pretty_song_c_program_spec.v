From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P070_509E_pretty_song_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib.
Module Export ProgramPredicates := P070_509E_pretty_song_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i64;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32;  * i64;  * i64;  * i64], void)%ctype
  (fun '((_ as s), ((_ as n), ((_ as term), ((_ as pre), (_ as pp))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full_shape term n )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )))
  (fun '((_ as s), ((_ as n), ((_ as term), ((_ as pre), (_ as pp))))) (_ : unit) =>
  (EX (terms: (@list Z))  (real_out: R) ,
  “ (Spec text real_out ) ”
  &&  “ (PrettyTerms text terms real_out ) ”
  &&  (CharArray.full s n text )
  **  (Int64Array.full term n terms )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape pp (n + 1 ) )))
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
