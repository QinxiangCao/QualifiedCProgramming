From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack Require Export multiple_knapsack_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_lib.
Module Export ProgramPredicates := multiple_knapsack_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module multipleKnapsack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (weights_l: (@list Z)),
ALL (values_l: (@list Z)),
ALL (counts_l: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as weights), ((_ as values), ((_ as counts), ((_ as n), (_ as capacity))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= capacity) ”
  &&  “ (capacity <= 1000) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ (((@Zlength Z) (values_l)) = n) ”
  &&  “ (((@Zlength Z) (counts_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge ((capacity + 1 ))) weights_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) values_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) values_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) counts_l ) ”
  &&  “ ((@Forall Z) (Z.ge (capacity)) counts_l ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full counts n counts_l )))
  (fun '((_ as weights), ((_ as values), ((_ as counts), ((_ as n), (_ as capacity))))) retval =>
  (“ (MultipleKnapsackAnswer weights_l values_l counts_l capacity retval ) ”
  &&  (IntArray.full weights n weights_l )
  **  (IntArray.full values n values_l )
  **  (IntArray.full counts n counts_l )))
  F.
End WithCEnv.
End multipleKnapsack.
End Specs.

Module FnPtrSpec.
Module multipleKnapsack.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "multipleKnapsack" ) ) Specs.multipleKnapsack.default.
End WithCEnv.
End multipleKnapsack.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
