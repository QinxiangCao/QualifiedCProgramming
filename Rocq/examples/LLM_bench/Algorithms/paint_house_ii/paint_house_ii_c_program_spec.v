From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.paint_house_ii Require Export paint_house_ii_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib.
Module Export ProgramPredicates := paint_house_ii_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module paint_house_ii.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (costs_l: (@list (@list Z))),
HoareFun ([ *  * i32; i32; i32], i32)%ctype
  (fun '((_ as costs), ((_ as n), (_ as k))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 1000) ”
  &&  “ ((n * k ) <= 1000000) ”
  &&  “ (((@Zlength (@list Z)) (costs_l)) = n) ”
  &&  “ ((@Forall Z) ((@eq Z) (k)) ((@map (@list Z) Z) ((@Zlength Z)) (costs_l)) ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.le (0)))) costs_l ) ”
  &&  “ ((@Forall (@list Z)) ((@Forall Z) ((Z.ge (10000)))) costs_l ) ”
  &&  (IntPtrArray2.full costs n costs_l )))
  (fun '((_ as costs), ((_ as n), (_ as k))) retval =>
  (“ (PaintHouseIIOptimalCost costs_l n k retval ) ”
  &&  (IntPtrArray2.full costs n costs_l )))
  F.
End WithCEnv.
End paint_house_ii.
End Specs.

Module FnPtrSpec.
Module paint_house_ii.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "paint_house_ii" ) ) Specs.paint_house_ii.default.
End WithCEnv.
End paint_house_ii.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
