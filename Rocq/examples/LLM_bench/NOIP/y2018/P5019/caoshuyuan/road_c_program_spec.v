From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan Require Export road_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan.road_lib.
Module Export ProgramPredicates := road_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minimum_days.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i64)%ctype
  (fun '((_ as n), (_ as depth)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  (IntArray.full depth n l )))
  (fun '((_ as n), (_ as depth)) retval =>
  (“ (MinimumRoadDays l retval ) ”
  &&  (IntArray.full depth n l )))
  F.
End WithCEnv.
End minimum_days.
End Specs.

Module FnPtrSpec.
Module minimum_days.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum_days" ) ) Specs.minimum_days.default.
End WithCEnv.
End minimum_days.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
