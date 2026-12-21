From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5015 Require Export title_c_program.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5015.title_lib.
Module Export ProgramPredicates := title_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_title.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (s: (@list Z)),
HoareFun ([ * i8], i32)%ctype
  (fun title =>
  (“ (1 <= ((@Zlength Z) (s))) ”
  &&  “ (((@Zlength Z) (s)) <= 7) ”
  &&  “ (valid_string s ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (s)))) -> (((((((48 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 57)) \/ ((65 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 90))) \/ ((97 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 122))) \/ (((@Znth Z) (k) (s) (0)) = 32)) \/ (((@Znth Z) (k) (s) (0)) = 10)) \/ (((@Znth Z) (k) (s) (0)) = 13))) ”
  &&  (store_string title s )))
  (fun title retval =>
  (“ (retval = (TitleCount (s))) ”
  &&  (store_string title s )))
  F.
End WithCEnv.
End count_title.
End Specs.

Module FnPtrSpec.
Module count_title.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_title" ) ) Specs.count_title.default.
End WithCEnv.
End count_title.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
