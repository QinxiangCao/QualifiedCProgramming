From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.rod_cutting Require Export rod_cutting_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.rod_cutting.rod_cutting_lib.
Module Export ProgramPredicates := rod_cutting_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module rod_cutting.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (price_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as price), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (price_l)) = (n + 1 )) ”
  &&  “ ((Znth 0 price_l 0) = 0) ”
  &&  “ ((@Forall Z) (Z.le (0)) price_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000)) price_l ) ”
  &&  (IntArray.full price (n + 1 ) price_l )))
  (fun '((_ as price), (_ as n)) retval =>
  (“ (RodCutOptimalRevenue price_l n retval ) ”
  &&  (IntArray.full price (n + 1 ) price_l )))
  F.
End WithCEnv.
End rod_cutting.
End Specs.

Module FnPtrSpec.
Module rod_cutting.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rod_cutting" ) ) Specs.rod_cutting.default.
End WithCEnv.
End rod_cutting.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
