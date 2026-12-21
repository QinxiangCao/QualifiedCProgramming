From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P040_81A_plug_in_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_lib.
Module Export ProgramPredicates := P040_81A_plug_in_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32;  * i8], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.undef_full out (n + 1 ) )))
  (fun '((_ as s), ((_ as n), (_ as out))) retval =>
  (EX (out_spec: (@list Z)) ,
  “ (Spec text out_spec ) ”
  &&  “ (retval = ((@Zlength Z) (out_spec))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out (((@Zlength Z) (out_spec)) + 1 ) ((@app Z) (out_spec) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (out_spec)) + 1 ) (n + 1 ) )))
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
