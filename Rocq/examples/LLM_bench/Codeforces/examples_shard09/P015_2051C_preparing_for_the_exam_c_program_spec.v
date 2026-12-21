From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P015_2051C_preparing_for_the_exam_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib.
Module Export ProgramPredicates := P015_2051C_preparing_for_the_exam_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i8;  * i32; i32;  * i8], void)%ctype :=
  fun F =>
ALL (missing: (@list Z)),
ALL (known_questions: (Z -> Prop)),
ALL (known_flags: (@list Z)),
HoareFun ([i32;  * i8;  * i32; i32;  * i8], void)%ctype
  (fun '((_ as n), ((_ as known), ((_ as a), ((_ as m), (_ as res))))) =>
  (“ (Pre n missing known_questions ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i missing 0)) /\ ((Znth i missing 0) <= n))) ”
  &&  “ forall (q : Z), ((known_questions q ) -> ((1 <= q) /\ (q <= n))) ”
  &&  “ (m = ((@Zlength Z) (missing))) ”
  &&  “ (KnownFlagsBridge n known_questions known_flags ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.undef_full res (m + 1 ) )))
  (fun '((_ as n), ((_ as known), ((_ as a), ((_ as m), (_ as res))))) (_ : unit) =>
  (EX (out: (@list Z))  (result_bytes: (@list Z)) ,
  “ (Spec n missing known_questions out ) ”
  &&  “ (ResultStringBridge out result_bytes ) ”
  &&  (CharArray.full known (n + 1 ) known_flags )
  **  (IntArray.full a m missing )
  **  (CharArray.full res (m + 1 ) result_bytes )))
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
