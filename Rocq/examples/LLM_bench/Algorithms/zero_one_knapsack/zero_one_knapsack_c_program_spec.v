From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack Require Export zero_one_knapsack_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_lib.
Module Export ProgramPredicates := zero_one_knapsack_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module zeroOneKnapsack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (weights_l: (@list Z)),
ALL (values_l: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as weights), ((_ as values), ((_ as n), (_ as capacity)))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 300) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (values_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) values_l ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )))
  (fun '((_ as weights), ((_ as values), ((_ as n), (_ as capacity)))) retval =>
  (“ (KnapsackMaxValue weights_l values_l n capacity retval ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )))
  F.
End WithCEnv.
End zeroOneKnapsack.
End Specs.

Module FnPtrSpec.
Module zeroOneKnapsack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "zeroOneKnapsack" ) ) Specs.zeroOneKnapsack.default.
End WithCEnv.
End zeroOneKnapsack.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
