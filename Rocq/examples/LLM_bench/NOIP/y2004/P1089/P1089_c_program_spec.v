From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1089 Require Export P1089_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1089.P1089_lib.
Module Export ProgramPredicates := P1089_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module savings_plan.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], i32)%ctype :=
  fun F =>
ALL (budgets: (@list Z)),
HoareFun ([ * i32], i32)%ctype
  (fun budget =>
  (“ ((@Forall Z) (Z.le (0)) budgets ) ”
  &&  “ ((@Forall Z) (Z.ge (349)) budgets ) ”
  &&  (IntArray.full budget 12 budgets )))
  (fun budget retval =>
  (“ (SavingsResult budgets retval ) ”
  &&  (IntArray.full budget 12 budgets )))
  F.
End WithCEnv.
End savings_plan.
End Specs.

Module FnPtrSpec.
Module savings_plan.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "savings_plan" ) ) Specs.savings_plan.default.
End WithCEnv.
End savings_plan.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
