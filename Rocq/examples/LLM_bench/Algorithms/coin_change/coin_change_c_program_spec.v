From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.coin_change Require Export coin_change_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib.
Module Export ProgramPredicates := coin_change_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module coinChange.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (coins_l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as coins), ((_ as coinsSize), (_ as amount))) =>
  (“ (0 <= coinsSize) ”
  &&  “ (coinsSize <= 100000) ”
  &&  “ (0 <= amount) ”
  &&  “ (amount <= 100000) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_l ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) coins_l ) ”
  &&  (IntArray.full coins coinsSize coins_l )))
  (fun '((_ as coins), ((_ as coinsSize), (_ as amount))) retval =>
  (“ (MaxReachableAmount coins_l amount retval ) ”
  &&  (IntArray.full coins coinsSize coins_l )))
  F.
End WithCEnv.
End coinChange.
End Specs.

Module FnPtrSpec.
Module coinChange.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "coinChange" ) ) Specs.coinChange.default.
End WithCEnv.
End coinChange.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
