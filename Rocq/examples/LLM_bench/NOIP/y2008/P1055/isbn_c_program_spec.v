From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1055 Require Export isbn_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1055.isbn_lib.
Module Export ProgramPredicates := isbn_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module isbn_correct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8],  * i8)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i8],  * i8)%ctype
  (fun s =>
(orp
  (“ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (CharArray.full s 14 l ))
  (“ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (CharArray.full s 14 l ))))
  (fun s retval =>
  (EX (out: (@list Z)) ,
  “ (retval = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )))
  F.
End WithCEnv.
End isbn_correct.
End Specs.

Module FnPtrSpec.
Module isbn_correct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "isbn_correct" ) ) Specs.isbn_correct.default.
End WithCEnv.
End isbn_correct.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
