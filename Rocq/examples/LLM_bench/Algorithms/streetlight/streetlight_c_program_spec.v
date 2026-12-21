From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.streetlight Require Export streetlight_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.streetlight.streetlight_lib.
Module Export ProgramPredicates := streetlight_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (pos_l: (@list Z)),
ALL (power_l: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as pos), ((_ as power), ((_ as n), (_ as c)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= n) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (power_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) pos_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) pos_l ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ ((i + 1 ) < n)) -> ((Znth i pos_l 0) < (Znth (i + 1 ) pos_l 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) power_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) power_l ) ”
  &&  (IntArray.full pos n pos_l )
  **  (IntArray.full power n power_l )))
  (fun '((_ as pos), ((_ as power), ((_ as n), (_ as c)))) retval =>
  (“ (StreetlightTourMinimumEnergy pos_l power_l (c - 1 ) retval ) ”
  &&  (IntArray.full pos n pos_l )
  **  (IntArray.full power n power_l )))
  F.
End WithCEnv.
End solve.
End Specs.

Module FnPtrSpec.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End WithCEnv.
End solve.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
