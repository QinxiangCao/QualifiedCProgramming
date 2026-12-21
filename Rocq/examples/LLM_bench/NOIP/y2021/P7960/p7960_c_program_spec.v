From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7960 Require Export p7960_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7960.p7960_lib.
Module Export ProgramPredicates := p7960_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module number_game_answer.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (built_answers: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as answers), (_ as number)) =>
  (“ (1 <= number) ”
  &&  “ (number <= 10000000) ”
  &&  “ (CompletedAnswerSuffix built_answers 0 ) ”
  &&  (IntArray.full answers 10000001 built_answers )))
  (fun '((_ as answers), (_ as number)) retval =>
  (“ (NumberGameAnswer number retval ) ”
  &&  (IntArray.full answers 10000001 built_answers )))
  F.
End WithCEnv.
End number_game_answer.
Module build_number_answers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (before_flags: (@list Z)),
ALL (before_answers: (@list Z)),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as forbidden), (_ as answers)) =>
  (“ forall (number : Z), (((1 <= number) /\ (number <= 10000000)) -> (((@Znth Z) (number) (before_flags) (0)) = 0)) ”
  &&  (IntArray.full forbidden 10000001 before_flags )
  **  (IntArray.full answers 10000001 before_answers )))
  (fun '((_ as forbidden), (_ as answers)) (_ : unit) =>
  (EX (after_flags: (@list Z))  (after_answers: (@list Z)) ,
  “ (CompletedAnswerSuffix after_answers 0 ) ”
  &&  (IntArray.full forbidden 10000001 after_flags )
  **  (IntArray.full answers 10000001 after_answers )))
  F.
End WithCEnv.
End build_number_answers.
Module has_seven_digit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun value =>
  (“ (0 <= value) ”
  &&  “ (value <= 10000000) ”
  &&  emp))
  (fun value retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (ContainsDecimalSeven value ) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ ~((ContainsDecimalSeven value )) ”
  &&  emp)))
  F.
End WithCEnv.
End has_seven_digit.
End Specs.

Module FnPtrSpec.
Module number_game_answer.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "number_game_answer" ) ) Specs.number_game_answer.default.
End WithCEnv.
End number_game_answer.
Module build_number_answers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_number_answers" ) ) Specs.build_number_answers.default.
End WithCEnv.
End build_number_answers.
Module has_seven_digit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "has_seven_digit" ) ) Specs.has_seven_digit.default.
End WithCEnv.
End has_seven_digit.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
